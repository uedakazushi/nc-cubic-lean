/- On all test algebras GL modulo scalar matrices injects into PGL;
on local test algebras it describes all sections. -/
module
public import NcCubic.PaperRelativePGLFunctor

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family ProjectiveAut
variable {N : ℕ} [NeZero N] {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

omit [NeZero N] [Algebra ℂ A] in
theorem project_surjective : Function.Surjective (ProjectiveAut.project : Change N A → PGLN N A) := by
  intro p
  obtain ⟨g,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective p
  exact ⟨(g,1),rfl⟩

def ofClass (p : PGLN N A) : Point N A :=
  Point.change (project_surjective p).choose

theorem ofClass_project (g : Change N A) :
    ofClass (ProjectiveAut.project g) = Point.change g :=
  (Point.change_eq_iff _ _).mpr (project_surjective _).choose_spec

theorem ofClass_mk (g : GLN N A) :
    ofClass (Matrix.ProjGenLinGroup.mk g) = Point.change (g,1) := ofClass_project (g,1)

def ofProjective (N : ℕ) [NeZero N] (A : Type) [CommRing A] [Algebra ℂ A] :
    PGLN N A →* Point N A where
  toFun := ofClass
  map_one' := by
    rw [← map_one (ProjectiveAut.project : Change N A →* PGLN N A),ofClass_project]
    rfl
  map_mul' g h := by
    obtain ⟨x,rfl⟩ := project_surjective g
    obtain ⟨y,rfl⟩ := project_surjective h
    rw [← map_mul,ofClass_project,Point.change_mul,ofClass_project,ofClass_project]

theorem ofProjective_base (f : A →ₐ[ℂ] B) (g : PGLN N A) :
    Point.base f (ofProjective N A g) =
      ofProjective N B (Matrix.ProjGenLinGroup.map f.toRingHom g) := by
  obtain ⟨x,rfl⟩ := project_surjective g
  change Point.base f (ofClass (ProjectiveAut.project x)) =
    ofClass (ProjectiveAut.project (Change.base f.toRingHom x))
  rw [ofClass_project,ofClass_project,Point.base_change]

theorem ofProjective_injective : Function.Injective (ofProjective N A) := by
  intro g h
  obtain ⟨x,rfl⟩ := project_surjective g
  obtain ⟨y,rfl⟩ := project_surjective h
  change ofClass (ProjectiveAut.project x) = ofClass (ProjectiveAut.project y) → _
  rw [ofClass_project,ofClass_project,Point.change_eq_iff]
  exact id

theorem ofProjective_surjective [IsLocalRing A] : Function.Surjective (ofProjective N A) := by
  intro x
  obtain ⟨g,rfl⟩ := Point.lift x
  exact ⟨ProjectiveAut.project g,ofClass_project g⟩

def localEquiv (N : ℕ) [NeZero N] (A : Type) [CommRing A] [Algebra ℂ A] [IsLocalRing A] :
    PGLN N A ≃* Point N A :=
  MulEquiv.ofBijective (ofProjective N A) ⟨ofProjective_injective,ofProjective_surjective⟩

end NcCubic.Paper.RelativePGL
