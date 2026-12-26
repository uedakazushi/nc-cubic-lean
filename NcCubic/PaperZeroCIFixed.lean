/- Arbitrary fixed smooth ternary forms. The affine coordinates are
bijective onto the full space of homogeneous lifts of these forms. -/
module

public import NcCubic.PaperZeroCIGeneral

@[expose] public noncomputable section
namespace NcCubic.Paper.ResidualZero
open MvPolynomial AlgebraicGeometry CategoryTheory CriticalCover
open BlockRank (Potentials)
open PlaneGradient (restrict)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ}

theorem family_injective (f : Potentials k m) : Function.Injective (family f) := by
  intro p q h
  apply (basis k m).equivFun.symm.injective
  apply (variations k m).injective_subtype
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum, map_sum]
  simp only [map_smul,Submodule.subtype_apply]
  exact add_left_cancel (a := f) h

abbrev Ternary (k : ℕ) := Fin k → MvPolynomial (Fin 3) ℂ

def FixedSmooth (g : Ternary k) : Prop :=
  ∀ s, ∃ h : (g s).IsHomogeneous 3, g s ≠ 0 ∧
    Smooth (Geometry.CanonicalHypersurface.embedding (g s) h ≫
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 2)

def initial (m : ℕ) (g : Ternary k) : Potentials k m := fun s => rename Sum.inl (g s)

theorem restrict_initial (m : ℕ) (g : Ternary k) (s : Fin k) :
    restrict (initial m g s) = g s := by
  rw [initial,restrict,aeval_rename]
  exact aeval_X_left_apply _

variable {g : Ternary k}

theorem initial_planes (m : ℕ) (hg : FixedSmooth g) : SmoothPlanes (initial m g) := by
  constructor
  · intro s
    exact (hg s).choose.rename_isHomogeneous
  · intro s
    unfold SmoothPlane
    rw [restrict_initial]
    exact hg s

/-- There is a common nonempty principal open in the full space of lifts.
Smooth choices also meet every prescribed nonempty principal open. -/
def FixedGeneral (m : ℕ) (hg : FixedSmooth g) : Prop :=
  Function.Injective (family (initial m g)) ∧
  Set.range (family (initial m g)) =
    {f | (∀ s, (f s).IsHomogeneous 3) ∧ (∀ s, restrict (f s) = g s)} ∧
  Generally (fun p => SmoothData (family_planes (initial_planes m hg) p)) ∧
  ∀ q : MvPolynomial (Coeff k m) ℂ, q ≠ 0 →
    ∃ p, SmoothData (family_planes (initial_planes m hg) p) ∧ eval p q ≠ 0

theorem fixed_general (m : ℕ) (hg : FixedSmooth g) (hk : 0 < k) : FixedGeneral m hg := by
  have h := initial_planes m hg
  have hs := general h hk
  exact ⟨family_injective _,by simp only [family_range h,restrict_initial],hs,hs.dense⟩

end NcCubic.Paper.ResidualZero
