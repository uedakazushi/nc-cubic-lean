/- The differentials of the coordinate ratios generate the affine
cotangent module, hence their ordered wedges generate all p-forms. -/
module

public import NcCubic.PaperVanishingCompatible

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial exteriorPower
variable {r n p : ℕ} (Z : Variety r n) (a : Idx r)

abbrev kMap := coeff Z.proj (Z.U a)
abbrev chartForms (p : ℕ) := Forms (Z.kMap a) p
abbrev coordWedge (I : Fin p → Idx r) := wedge (Z.kMap a) p (Z.ratio a ∘ I)

theorem ratio_span : Submodule.span (Z.R a)
    (Set.range (LowTwist.d (Z.kMap a) ∘ Z.ratio a)) = ⊤ := by
  let := (Z.kMap a).toAlgebra
  rw [← top_le_iff, ← KaehlerDifferential.span_range_derivation ℂ (Z.R a),
    Submodule.span_le,Set.range_subset_iff]
  intro f
  obtain ⟨g,rfl⟩ := Z.sections_surjective a f
  induction g using MvPolynomial.induction_on with
  | C z =>
    have he : Z.sectionsMap a (C z) = algebraMap ℂ (Z.R a) z := Z.sections_coeff a z
    rw [he,Derivation.map_algebraMap]
    exact Submodule.zero_mem _
  | add _ _ hu hv =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hu hv
  | mul_X f i hf =>
    rw [map_mul,Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))) (Submodule.smul_mem _ _ hf)

theorem chart_induction {P : Z.chartForms a p → Prop} (w : Z.chartForms a p)
    (base : ∀ I : Fin p → Idx r, P (Z.coordWedge a I)) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v)) (smul : ∀ (c : Z.R a) u, P u → P (c • u)) :
    P w := by
  have hs := ιMulti_span_of_span (Z.R a) p (Omega (Z.kMap a)) (Z.ratio_span a)
  have hm : w ∈ (⊤ : Submodule (Z.R a) (Z.chartForms a p)) := Submodule.mem_top
  rw [← hs] at hm
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    choose I hI using fun i => hg (Set.mem_range_self i)
    rw [show g = LowTwist.d (Z.kMap a) ∘ Z.ratio a ∘ I from funext fun i => (hI i).symm]
    exact base I
  | zero => exact zero
  | add _ _ _ _ hu hv => exact add _ _ hu hv
  | smul c u _ hu => exact smul c u hu

theorem coordWedge_value (u : Z.Args p) (ha : u.x.coord a ≠ 0) (I : Fin p → Idx r) :
    (probe u a ha).value (Z.coordWedge a I) =
      (Matrix.of fun i j => dn u.x a (u.v j) (I i)).det := by
  rw [coordWedge,Probe.value_wedge]
  apply congrArg Matrix.det
  ext i j
  change (cJet u.x a ha (u.mem j) (Z.sectionsMap a (X (I i)))).snd = _
  rw [cJet_map,jetPoly_X]
  rfl

end NcCubic.Paper.LowTwist.Variety
