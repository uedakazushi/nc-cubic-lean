/- Quotient Poisson operations on the positive homogeneous opens
of the closed subscheme and compatibility under restriction. -/
module
public import NcCubic.PaperCILocalized
public import NcCubic.Geometry.HypersurfaceBasis
public import NcCubic.Geometry.BracketDescent
public import NcCubic.Geometry.HomogeneousSectionNaturality

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open AlgebraicGeometry CategoryTheory LowTwist Geometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} (Z : Variety r n)

abbrev OpensIndex (r : ℕ) := PositiveBasicIndex r
abbrev U (s : OpensIndex r) : Z.scheme.Opens := inc Z ⁻¹ᵁ positiveBasicOpen s
abbrev app (s : OpensIndex r) : Γ(ProjectiveAmbient r,positiveBasicOpen s) →+* Γ(Z.scheme,U Z s) :=
  pull Z s.2

theorem surj (s : OpensIndex r) : Function.Surjective (app Z s) :=
  (inc Z).app_surjective _ (Proj.isAffineOpen_basicOpen _ _ s.2.property s.1.pos)

theorem cover (V : Z.scheme.Opens) : V ≤ ⨆ s : {s // U Z s ≤ V}, U Z s.val := by
  obtain ⟨V,rfl⟩ := exists_ambient_open_of_closedImmersion (inc Z) V
  intro x hx
  obtain ⟨s,hs⟩ := TopologicalSpace.Opens.mem_iSup.mp (positiveBasicOpen_cover V
    (show inc Z x ∈ V from hx))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨s.val,fun _ hu => s.property hu⟩,hs⟩

theorem inter (s t : OpensIndex r) : ∃ u : OpensIndex r,
    positiveBasicOpen u = positiveBasicOpen s ⊓ positiveBasicOpen t := by
  refine ⟨⟨s.1 + t.1,⟨s.2.val * t.2.val,
    (show s.2.val.IsHomogeneous (s.1:ℕ) from s.2.property).mul
      (show t.2.val.IsHomogeneous (t.1:ℕ) from t.2.property)⟩⟩,?_⟩
  exact Proj.basicOpen_mul _ _ _

namespace Solution
variable {Z} (P : Solution Z)

abbrev op (s : OpensIndex r) := P.sections (h := s.2) s.2.property s.1.pos
def descended (s : OpensIndex r) := BracketDescent.operation (app Z s) (surj Z s) (P.op s)

theorem congruent (s : OpensIndex r) {a b a' b'}
    (ha : app Z s a = app Z s a') (hb : app Z s b = app Z s b') :
    app Z s (P.op s a b) = app Z s (P.op s a' b') :=
  BracketDescent.congr_of_kernel _ _ (HomogeneousSections.bracket_add_right _ _ _ _)
    (HomogeneousSections.bracket_skew _ _ P.skew _ _)
    (P.kernel_stable (h := s.2) s.2.property s.1.pos) ha hb

theorem descended_map (s : OpensIndex r) (a b) :
    P.descended s (app Z s a) (app Z s b) = app Z s (P.op s a b) :=
  BracketDescent.operation_map _ _ _ (fun ha hb => P.congruent s ha hb) a b

theorem natural {s t : OpensIndex r} (h : positiveBasicOpen t ≤ positiveBasicOpen s)
    (ht : U Z t ≤ U Z s) (a b : Γ(Z.scheme,U Z s)) :
    (Z.scheme.presheaf.map (homOfLE ht).op) (P.descended s a b) =
      P.descended t ((Z.scheme.presheaf.map (homOfLE ht).op) a)
        ((Z.scheme.presheaf.map (homOfLE ht).op) b) := by
  apply BracketDescent.operation_natural (app Z s) (surj Z s) _
    (fun ha hb => P.congruent s ha hb) (app Z t) (surj Z t) _
    (fun ha hb => P.congruent t ha hb)
    (((ProjectiveAmbient r).presheaf.map (homOfLE h).op).hom)
    ((Z.scheme.presheaf.map (homOfLE ht).op).hom)
  · intro x
    exact (congrArg (fun φ => φ.hom x) ((inc Z).naturality (homOfLE h).op)).symm
  · exact homogeneousSectionBracket_restrict_le P.q P.hom s.1.pos
      s.2.property t.1.pos t.2.property h

end Solution
end NcCubic.Paper.CIJacobian
