/- A determinant principal open in affine N²-space.  The missing
matrix coefficient is fixed to one, and its slot records the scalar. -/
module
public import NcCubic.PaperRelativeGroupFunctor

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

def freeMatrix (i : Entry N) (v : Entry N → A) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun r c => if (r,c) = i then 1 else v (r,c)

def denominator (i j : Entry N) (v : Entry N → A) : A :=
  v i * (freeMatrix i v).det * (freeMatrix i v).adjugate j.2 j.1

theorem freeMatrix_map (i : Entry N) (v : Entry N → A) (f : A →+* B) :
    (freeMatrix i v).map f = freeMatrix i (f ∘ v) := by
  ext r c
  simp only [freeMatrix,Matrix.map_apply,Matrix.of_apply,Function.comp_apply]
  split <;> simp

theorem denominator_map (i j : Entry N) (v : Entry N → A) (f : A →+* B) :
    f (denominator i j v) = denominator i j (f ∘ v) := by
  have he := congrArg (fun M : Matrix (Fin N) (Fin N) B => M j.2 j.1)
    (f.map_adjugate (freeMatrix i v))
  simp only [RingHom.mapMatrix_apply,freeMatrix_map,Matrix.map_apply] at he
  rw [denominator,map_mul,map_mul,RingHom.map_det,RingHom.mapMatrix_apply,freeMatrix_map,he]
  rfl

def encode (i : Entry N) (g : Change N A) : Entry N → A :=
  fun k => if k = i then ↑g.2 else entry g true k

theorem encode_matrix (i : Entry N) (g : Change N A) (h : entry g true i = 1) :
    freeMatrix i (encode i g) = g.1.val := by
  ext a b
  change (if (a,b) = i then 1 else encode i g (a,b)) = entry g true (a,b)
  by_cases he : (a,b) = i <;> simp [he,encode,h]

theorem adjugate_GL (g : GLN N A) : g.val.adjugate = g.val.det • (g⁻¹).val := by
  calc
    _ = g.val.adjugate * g.val * (g⁻¹).val := by rw [mul_assoc,Units.mul_inv,mul_one]
    _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]

theorem encode_open (i j : Entry N) (g : Change N A) (h : entry g true i = 1) :
    IsUnit (denominator i j (encode i g)) ↔ IsUnit (mixed (raw g) i j) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
  rw [denominator,encode_matrix i g h,adjugate_GL,Matrix.smul_apply,smul_eq_mul,
    mixed_raw,h,one_mul]
  simp only [IsUnit.mul_iff,hd,encode,ite_true,Units.isUnit,true_and]
  rfl

theorem decode_exists (i j : Entry N) (v : Entry N → A) (hv : IsUnit (denominator i j v)) :
    ∃ g : Change N A, entry g true i = 1 ∧ encode i g = v ∧
      IsUnit (mixed (raw g) i j) := by
  obtain ⟨⟨⟨u,hu⟩,hd⟩,_⟩ := (show (IsUnit (v i) ∧ IsUnit (freeMatrix i v).det) ∧ _ from
    (IsUnit.mul_iff.mp hv).imp_left IsUnit.mul_iff.mp)
  obtain ⟨M,hM⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hd
  let g : Change N A := (M,u)
  have he (k : Entry N) : entry g true k = if k = i then 1 else v k := by
    change M.val k.1 k.2 = _
    rw [hM]
    rfl
  have hi : entry g true i = 1 := by simp [he]
  have henc : encode i g = v := by
    funext k
    change (if k = i then ↑u else entry g true k) = _
    by_cases hk : k = i <;> simp [hk,he,hu]
  exact ⟨g,hi,henc,(encode_open i j g hi).mp (henc.symm ▸ hv)⟩

end NcCubic.Paper.RelativeGroup
