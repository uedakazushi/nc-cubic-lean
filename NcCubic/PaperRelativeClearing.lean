/- A polynomial certificate for belonging to the dense image of the
normalized chart. The factor for each block clears its Cramer denominators. -/
module
public import NcCubic.PaperRelativeChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial
variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m)
  {A B : Type} [CommRing A] [CommRing B] (M : Square N A)

def scale (s : Fin k) := Fermat.plucker (active e M s) (pivot e s)

def clearedColumn (s : Fin k) : Fermat.Frame N A :=
  fun a i => (if a = 0 then scale e M s else 1) *
    Fermat.plucker (active e M s) (Function.update (pivot e s) a i)

theorem cleared_pivot (s : Fin k) (a b : Fin 3) :
    clearedColumn e M s a (pivot e s b) =
      scale e M s * (if a = b then if a = 0 then scale e M s else 1 else 0) := by
  by_cases h : a = b
  · subst b
    simp only [clearedColumn,Function.update_eq_self,ite_true,scale]
    rw [mul_comm]
  · have he : Fermat.plucker (active e M s)
        (Function.update (pivot e s) a (pivot e s b)) = 0 :=
      Fermat.plucker_repeat _ _ h (by simp [Ne.symm h])
    rw [clearedColumn,he,mul_zero,ite_eq_right h,mul_zero]

theorem cleared_plucker (s : Fin k) (i : Fermat.Triple N) :
    Fermat.plucker (clearedColumn e M s) i =
      scale e M s ^ 3 * Fermat.plucker (active e M s) i := by
  let q : Fin 3 → A := fun a => if a = 0 then scale e M s else 1
  let T := Matrix.of fun a b => Fermat.plucker (active e M s)
    (Function.update (pivot e s) a (i b))
  have he : Matrix.of (fun a b => clearedColumn e M s a (i b)) = Matrix.diagonal q * T := by
    ext a b
    rw [Matrix.diagonal_mul]
    rfl
  have hq : (Matrix.diagonal q).det = scale e M s := by
    simp [Matrix.det_diagonal,q]
  rw [Fermat.plucker,he,Matrix.det_mul,hq]
  have ht : T.det = scale e M s ^ 2 * Fermat.plucker (active e M s) i :=
    Fermat.cramer_plucker (active e M s) (pivot e s) i
  rw [ht]
  ring

def cleared : Square N A := Matrix.of fun i j =>
  Sum.elim (fun p => clearedColumn e M p.1 p.2 i) (fun _ => if j = i then 1 else 0) (e j)

def certificate : A := M.det * (cleared e M).det * ∏ s, scale e M s

theorem scale_map (f : A →+* B) (s : Fin k) :
    f (scale e M s) = scale e (f.mapMatrix M) s :=
  Fermat.map_plucker f _ _

theorem cleared_map (f : A →+* B) : f.mapMatrix (cleared e M) = cleared e (f.mapMatrix M) := by
  ext i j
  simp only [cleared,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply]
  cases e j with
  | inl p =>
    simp only [Sum.elim_inl,clearedColumn,map_mul,apply_ite f,map_one,scale_map,Fermat.map_plucker]
    rfl
  | inr u => simp

theorem certificate_map (f : A →+* B) : f (certificate e M) = certificate e (f.mapMatrix M) := by
  simp only [certificate,map_mul,map_prod,scale_map,RingHom.map_det,cleared_map]

theorem scale_one (s : Fin k) : scale e (1 : Square N A) s = 1 := by
  have he : Matrix.of (fun a b => active e (1 : Square N A) s a (pivot e s b)) = 1 := by
    ext a b
    simp [active,Matrix.one_apply,(pivot_injective e s).eq_iff,eq_comm]
  rw [scale,Fermat.plucker,he,Matrix.det_one]

theorem cleared_one : cleared e (1 : Square N A) = 1 := by
  ext i j
  rw [cleared,Matrix.of_apply,Matrix.one_apply]
  generalize hj : e j = w
  cases w with
  | inl p =>
    have he : pivot e p.1 p.2 = j := by rw [pivot,Prod.mk.eta,← hj,Equiv.symm_apply_apply]
    rw [Sum.elim_inl,← he]
    by_cases h : i ∈ Set.range (pivot e p.1)
    · obtain ⟨a,rfl⟩ := h
      rw [cleared_pivot]
      simp [scale_one,(pivot_injective e p.1).eq_iff,eq_comm]
    · have hn (a : Fin 3) : i ≠ pivot e p.1 a := fun h' => h ⟨a,h'.symm⟩
      rw [clearedColumn,Fermat.plucker_zero_column _ _ p.2,mul_zero,ite_eq_right (hn _)]
      intro a
      simp [active,hn]
  | inr u => simp [eq_comm]

theorem certificate_one : certificate e (1 : Square N A) = 1 := by
  simp [certificate,scale_one,cleared_one]

end NcCubic.Paper.Relative
