/- Existence on a standard homogeneous chart of a normalized
presentation by global sections, with no reducedness assumptions. -/
module
public import NcCubic.PaperRelativePGLFormula
public import StacksFrontier.AlgebraicGeometry.Scheme.SpecRingHomEquiv

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Charts
open AlgebraicGeometry CategoryTheory HomogeneousLocalization DegreeOneChart Opposite
variable {S : Scheme.{0}} {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} (hs : s ∈ 𝒜 1)

include hs in
theorem exists_of_chart (x : S ⟶ Proj 𝒜) (hx : Set.range x ⊆ Proj.basicOpen 𝒜 s) :
    ∃ f : A →+* Γ(S,⊤), f s = 1 ∧
      ∀ h : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤,
        Proj.fromOfGlobalSections 𝒜 f h = x := by
  let a := Proj.awayι 𝒜 s hs Nat.one_pos
  have ha : Set.range x ⊆ Set.range a := by
    change Set.range x ⊆ a.opensRange
    unfold a
    rw [Proj.opensRange_awayι]
    exact hx
  let q := IsOpenImmersion.lift a x ha
  let w := specRingHomEquiv (Away 𝒜 s) S q
  have hw : S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom w) = q := by
    have he := (specRingHomEquiv (Away 𝒜 s) S).symm_apply_apply q
    change ΓSpec.adjunction.homEquiv S (op (.of _)) (CommRingCat.ofHom w).op = q at he
    erw [Adjunction.homEquiv_unit] at he
    exact he
  refine ⟨w.comp (dehom 𝒜 hs),by change w (dehom 𝒜 hs s) = 1; rw [dehom_self,map_one],?_⟩
  intro h
  rw [formula 𝒜 hs _ h (by change w (dehom 𝒜 hs s) = 1; rw [dehom_self,map_one]) w (fun _ => rfl),
    ← Category.assoc,hw]
  exact IsOpenImmersion.lift_fac _ _ _

end NcCubic.Paper.RelativePGL.Charts
