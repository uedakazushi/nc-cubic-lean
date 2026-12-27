/- Comparison along the graph determines the geometric pushforward
uniquely. Every point has an affine common refinement on which the
test biderivation exists. -/
module
public import NcCubic.PaperAutRefinement
public import NcCubic.PaperAutRestriction
public import NcCubic.PaperAutPushPoint
public import NcCubic.PaperFamilyJacobiScheme

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family JacobiEquations
open ProjectiveAut (group lift)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R]

theorem Pushes.unique {F : Equation (n+1) A} {φ : Aut (over F)} {B C C' : Bivector F}
    (h : Pushes F φ B C) (h' : Pushes F φ B C') : C = C' := by
  apply Bivector.ext
  intro j k l
  apply graph_eq F φ j
  intro i R _ s t hs he
  let := s.toAlgebra
  have : Algebra.Etale (F.Chart i) R := hs
  obtain ⟨D⟩ := Restriction.exists_of_etale (R := R) (B.bracket i)
  exact (h i j s t he D _ _).symm.trans (h' i j s t he D _ _)

variable [Algebra ℂ A]

theorem pushes_iff (F : Equation (n+1) A) (g : group F)
    (P : Exterior (n+1) A) (C : Bivector F) :
    Pushes F (action F g) (F.bivector P) C ↔ C = F.bivector (Change.tensor (lift F g) P) :=
  ⟨fun h => h.unique (action_pushes F g P),fun h => h.symm ▸ action_pushes F g P⟩

theorem unique_pushforward (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1) (hLin : LinearAction.Linear F)
    (φ : Constant.aut F A) (B : Bivector (Constant.source F A)) :
    ∃! C, Pushes (Constant.source F A) φ B C := by
  obtain ⟨P,rfl⟩ := ((Constant.source F A).bivector_bijective hN).2 B
  have h := equivalence_pushes F hN hLin φ P
  exact ⟨_,h,fun C hC => hC.unique h⟩

variable [Algebra A R] [Algebra ℂ R]

omit [Algebra ℂ A] in
/-- On test points of the Poisson scheme, the coordinate action is
characterized by geometric pushforward of the represented brackets. -/
theorem pushes_point_iff (F : Equation (n+1) A) (hN : 5 ≤ n+1)
    (g : group F) (x y : ChartAlgebra F.form →ₐ[A] R) :
    let G := F.base (algebraMap A R)
    Pushes G (action G (ProjectiveAut.groupMap F (algebraMap A R) g))
      (F.representPoisson hN x).val (F.representPoisson hN y).val ↔
    y = x.comp (ProjectiveAut.action F g).toAlgHom := by
  have h := action_pushes_point F g x
  exact ⟨fun h' => (F.representPoisson hN).injective (Subtype.ext (h'.unique h)),
    fun he => he.symm ▸ h⟩

end NcCubic.Paper.SchemeAut
