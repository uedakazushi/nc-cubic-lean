/- The group of projective linear automorphisms of the cubic. A lift
records the scalar carrying the transformed equation back to the
chosen generator of the tautological line. -/
module
public import NcCubic.PaperFamilyTransition

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial JacobiEquations
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B] (F : Equation N A)

def stabilizer : Subgroup (Change N A) where
  carrier := {g | Change.cubic g F.form = F.form}
  one_mem' := Change.cubic_one _
  mul_mem' {g h} hg hh := (Change.cubic_mul g h F.form).trans
    ((congrArg (Change.cubic g) hh).trans hg)
  inv_mem' {g} hg := by
    change Change.cubic g⁻¹ F.form = F.form
    calc
      _ = Change.cubic g⁻¹ (Change.cubic g F.form) := congrArg _ (Eq.symm hg)
      _ = F.form := by rw [← Change.cubic_mul,inv_mul_cancel,Change.cubic_one]

theorem mem_stabilizer (g : Change N A) :
    g ∈ stabilizer F ↔ C (g.2 : A) * transform g.1 F.form = F.form := Iff.rfl

theorem mem_stabilizer_iff (g : Change N A) :
    g ∈ stabilizer F ↔ aeval (linearForm g.1.val) F.form = C (g.2 : A) * F.form := by
  have he (k h : GLN N A) (hh : k*h = 1) :
      transform k (transform h F.form) = F.form := by
    rw [← AlgHom.comp_apply,← transform_mul,hh,transform_one,AlgHom.id_apply]
  have hh : aeval (linearForm g.1.val) F.form = transform g.1⁻¹ F.form := by
    rw [transform,inv_inv]
  rw [mem_stabilizer,hh]
  constructor
  · intro h
    have h' := congrArg (transform g.1⁻¹) h
    rw [map_mul,transform_C,he _ _ (inv_mul_cancel _)] at h'
    exact h'.symm
  · intro h
    have h' := congrArg (transform g.1) h
    rw [he _ _ (mul_inv_cancel _),map_mul,transform_C] at h'
    exact h'.symm

theorem center_mem (u : Aˣ) : Change.center N u ∈ stabilizer F :=
  Change.center_cubic u F.homogeneous

def project : Change N A →* PGLN N A :=
  Matrix.ProjGenLinGroup.mk.comp (MonoidHom.fst _ _)

def group : Subgroup (PGLN N A) := (stabilizer F).map project

theorem mem_group (g : GLN N A) :
    Matrix.ProjGenLinGroup.mk g ∈ group F ↔
      ∃ u : Aˣ, aeval (linearForm g.val) F.form = C (u : A) * F.form := by
  constructor
  · rintro ⟨h,hh,he⟩
    obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (show
      Matrix.ProjGenLinGroup.mk h.1 = Matrix.ProjGenLinGroup.mk g from he)
    refine ⟨(h * Change.center N u).2,?_⟩
    subst g
    exact (mem_stabilizer_iff F (h * Change.center N u)).mp ((stabilizer F).mul_mem hh (center_mem F u))
  · rintro ⟨u,hu⟩
    exact ⟨(g,u),(mem_stabilizer_iff F (g,u)).mpr hu,rfl⟩

theorem project_center (N : ℕ) (u : Aˣ) : project (Change.center N u) = 1 :=
  Matrix.ProjGenLinGroup.mk_scalar u

theorem same_lift (hN : 0 < N) {g h : Change N A}
    (hg : g ∈ stabilizer F) (hh : h ∈ stabilizer F) (he : g.1 = h.1) : g = h := by
  refine Prod.ext he (Units.ext (F.form_injective hN ?_))
  dsimp only
  rw [smul_eq_C_mul,smul_eq_C_mul,← (mem_stabilizer_iff F g).mp hg,
    ← (mem_stabilizer_iff F h).mp hh,he]

theorem project_eq (hN : 0 < N) {g h : Change N A}
    (hg : g ∈ stabilizer F) (hh : h ∈ stabilizer F) :
    project g = project h ↔ ∃ u : Aˣ, g * Change.center N u = h := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (show
      Matrix.ProjGenLinGroup.mk g.1 = Matrix.ProjGenLinGroup.mk h.1 from he)
    exact ⟨u,same_lift F hN ((stabilizer F).mul_mem hg (center_mem F u)) hh hu⟩
  · rintro ⟨u,rfl⟩
    rw [map_mul,project_center,mul_one]

theorem base_mem (f : A →+* B) {g : Change N A} (hg : g ∈ stabilizer F) :
    Change.base f g ∈ stabilizer (F.base f) :=
  (Change.cubic_base g f F.form).trans (congrArg (map f) hg)

def groupMap (f : A →+* B) : group F →* group (F.base f) where
  toFun g := ⟨Matrix.ProjGenLinGroup.map f g.val,by
    obtain ⟨h,hh,he⟩ := g.property
    exact ⟨Change.base f h,base_mem F f hh,congrArg (Matrix.ProjGenLinGroup.map f) he⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

end NcCubic.Paper.ProjectiveAut
