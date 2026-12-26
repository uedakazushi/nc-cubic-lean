/- Coordinates for lifts of projective isomorphisms. Both inverse matrices
and inverse scale factors are included so this presentation works over
arbitrary rings. -/
module
public import NcCubic.PaperFixedUnramified

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut.Slice
open Family MvPolynomial
variable {N : ℕ} {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]

abbrev Vars (N : ℕ) := Bool × Option (Fin N × Fin N)

def entries (x : Vars N → A) (b : Bool) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => x (b,some (i,j))

def coords (g : Change N A) : Vars N → A
  | (true,some (i,j)) => g.1.val i j
  | (false,some (i,j)) => g.1.inv i j
  | (true,none) => g.2.val
  | (false,none) => g.2.inv

theorem coords_base (f : A →+* B) (g : Change N A) :
    coords (Change.base f g) = f ∘ coords g := by
  funext x
  rcases x with ⟨_|_,_|⟨i,j⟩⟩ <;> rfl

theorem coords_injective : Function.Injective (coords (N := N) (A := A)) := by
  intro g h he
  refine Prod.ext (Units.ext ?_) (Units.ext (congrFun he (true,none)))
  ext i j
  exact congrFun he (true,some (i,j))

variable [Algebra ℂ A] [Algebra ℂ B]

def defects (F E : Form N A) (x : Vars N → A) : Form N A :=
  C (x (true,none)) * aeval (linearForm (entries x false)) F - E

abbrev Relations (N : ℕ) := Vars N ⊕ (Fin N →₀ ℕ)

def relation (F E : Form N A) (L : Functional N) (x : Vars N → A) : Relations N → A
  | .inl (b,some (i,j)) => (entries x b * entries x (!b) - 1) i j
  | .inl (true,none) => x (true,none) * x (false,none) - 1
  | .inl (false,none) => measure L (entries x true) - 1
  | .inr d => (defects F E x).coeff d

omit [Algebra ℂ A] [Algebra ℂ B] in
theorem entries_map (f : A →+* B) (x : Vars N → A) (b : Bool) :
    entries (f ∘ x) b = (entries x b).map f := rfl

omit [Algebra ℂ A] [Algebra ℂ B] in
theorem defects_base (f : A →+* B) (F E : Form N A) (x : Vars N → A) :
    defects (map f F) (map f E) (f ∘ x) = map f (defects F E x) := by
  rw [defects,defects,map_sub,map_mul,map_C,entries_map]
  congr 2
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF => simp only [map_mul,map_X,aeval_X,hF,linear_base]

theorem relation_base (f : A →ₐ[ℂ] B) (F E : Form N A) (L : Functional N)
    (x : Vars N → A) (d : Relations N) :
    relation (map f.toRingHom F) (map f.toRingHom E) L (f ∘ x) d = f (relation F E L x d) := by
  rcases d with ⟨b,_|⟨i,j⟩⟩|d
  · cases b
    · exact (congrArg (· - 1) (measure_base L f (entries x true))).trans
        (by rw [relation,map_sub,map_one])
    · simp [relation]
  · have h : (entries x b * entries x (!b) - 1).map f =
        entries (f ∘ x) b * entries (f ∘ x) (!b) - 1 :=
      show f.toRingHom.mapMatrix (entries x b * entries x (!b) - 1) = _ from
        by rw [map_sub,map_mul,map_one]; rfl
    exact (congrArg (fun M => M i j) h).symm
  · change (defects _ _ (f.toRingHom ∘ x)).coeff d = _
    rw [defects_base,coeff_map]
    rfl

abbrev Isom (F E : Equation N A) (L : Functional N) :=
  {g : Change N A // Change.cubic g F.form = E.form ∧ measure L g.1.val = 1}

variable (F E : Equation N A) (L : Functional N)

theorem coords_rel (g : Isom F E L) (d : Relations N) :
    relation F.form E.form L (coords g.val) d = 0 := by
  rcases d with ⟨b,_|⟨i,j⟩⟩|d
  · cases b
    · exact sub_eq_zero.mpr g.property.2
    · exact sub_eq_zero.mpr g.val.2.val_inv
  · cases b
    · exact congrFun (congrFun (sub_eq_zero.mpr g.val.1.inv_val) i) j
    · exact congrFun (congrFun (sub_eq_zero.mpr g.val.1.val_inv) i) j
  · change (Change.cubic g.val F.form - E.form).coeff d = 0
    rw [g.property.1,sub_self,AddMonoidAlgebra.coeff_zero]
    rfl

theorem isom_of_rel (x : Vars N → A) (h : ∀ d, relation F.form E.form L x d = 0) :
    ∃ g : Isom F E L, coords g.val = x := by
  have hm (b : Bool) : entries x b * entries x (!b) = 1 := by
    apply sub_eq_zero.mp
    ext i j
    exact h (.inl (b,some (i,j)))
  have hu : x (true,none) * x (false,none) = 1 := sub_eq_zero.mp (h (.inl (true,none)))
  let g : Change N A := (⟨entries x true,entries x false,hm true,hm false⟩,
    ⟨x (true,none),x (false,none),hu,(mul_comm _ _).trans hu⟩)
  refine ⟨⟨g,?_,sub_eq_zero.mp (h (.inl (false,none)))⟩,?_⟩
  · apply sub_eq_zero.mp
    ext d
    rw [AddMonoidAlgebra.coeff_zero]
    exact h (.inr d)
  · funext d
    rcases d with ⟨_|_,_|⟨i,j⟩⟩ <;> rfl

end NcCubic.Paper.ProjectiveAut.Slice
