/- The transverse level-set coordinates have dimension 2k. Their tangent
maps to projective space and to X are injective with exactly the required
Hamiltonian images. -/
module
public import NcCubic.PaperIntegralsMaximal

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module
variable {k m : ℕ}

abbrev Vertical (f : Potentials k m) (x : Space k m) := (dvalues (system f) x).ker

def toAmbient (f : Potentials k m) (x : Space k m) :
    Vertical f x →ₗ[ℂ] ProjectiveTangent x :=
  (ℂ ∙ x).mkQ.comp (Vertical f x).subtype

theorem toAmbient_apply (f : Potentials k m) (x : Space k m) (v : Vertical f x) :
    toAmbient f x v = (ℂ ∙ x).mkQ v.val := rfl

theorem vertical_tangent {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (v : Vertical f x) :
    differential F x v.val = 0 := by
  have h : dvalues (system f) x v.val = 0 := v.property
  rw [← sumActive_dvalues hsum,h]
  simp [sumActive]

def toCubic {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s) (x : Space k m) :
    Vertical f x →ₗ[ℂ] tangent F x :=
  (toAmbient f x).codRestrict _ fun v => ⟨v.val,vertical_tangent hsum x v,rfl⟩

theorem toCubic_apply {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (x : Space k m) (v : Vertical f x) :
    (toCubic hsum x v).val = toAmbient f x v := rfl

theorem vertical_dimensions {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {x : Space k m} (hx : x ≠ 0) (hr : RegularAt F x) :
    finrank ℂ (Vertical f x) = 2*k ∧ Function.Injective (toAmbient f x) ∧
    (toAmbient f x).range = (ambientSharp F x).range := by
  have he : (sharp m (grad F x)).range = Vertical f x := sharp_eq_ker hsum x hr.1
  obtain ⟨hd,hq⟩ := regular_ranks hx hr
  rw [he] at hd
  refine ⟨hd,?_,?_⟩
  · intro v w hv
    have h : v.val - w.val ∈ ℂ ∙ x := (Submodule.Quotient.eq _).mp hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    by_cases h0 : c = 0
    · rw [h0,zero_smul] at hc
      exact Subtype.ext (sub_eq_zero.mp hc.symm)
    exfalso
    apply hr.2
    have hmem := (Vertical f x).smul_mem c⁻¹ ((Vertical f x).sub_mem v.property w.property)
    rw [← hc,inv_smul_smul₀ h0] at hmem
    exact he.symm ▸ hmem
  · symm
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨φ,rfl⟩
      let ψ := (ℂ ∙ x).mkQ.dualMap φ
      exact ⟨⟨_,sharp_le_ker hsum x ⟨ψ,rfl⟩⟩,rfl⟩
    · exact (toAmbient f x).finrank_range_le.trans_eq (hd.trans hq.symm)

theorem vertical_cubic {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {x : Space k m} (hx : x ≠ 0) (hr : RegularAt F x) :
    Function.Injective (toCubic hsum x) ∧
    (toCubic hsum x).range = (restrictedSharp F x).range := by
  obtain ⟨hd,hi,he⟩ := vertical_dimensions hsum hx hr
  constructor
  · exact fun _ _ h => hi (congrArg Subtype.val h)
  · symm
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨φ,rfl⟩
      have h : ambientSharp F x (Subspace.dualLift (tangent F x) φ) ∈ (toAmbient f x).range := by
        rw [he]
        exact LinearMap.mem_range_self _ _
      obtain ⟨v,hv⟩ := h
      exact ⟨v,Subtype.ext hv⟩
    · rw [restricted_rank,ambientSharp,(regular_ranks hx hr).2]
      exact (toCubic hsum x).finrank_range_le.trans_eq hd

/-- The entire germ of an analytic parametrization of a fixed affine
level set is tangent to the Hamiltonian distribution after projection. -/
theorem tangent_of_constant {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → Space k m} {x : E} (hg : AnalyticAt ℂ g x)
    (hx : g x ≠ 0) (hr : RegularAt F (g x)) {z : Values k m}
    (h : ∀ᶠ t in 𝓝 x, values (system f) (g t) = z) (v : E) :
    (ℂ ∙ g x).mkQ (fderiv ℂ g x v) ∈ (ambientSharp F (g x)).range := by
  have he : values (system f) ∘ g =ᶠ[𝓝 x] Function.const E z := h
  have hd : fderiv ℂ (values (system f) ∘ g) x = 0 :=
    he.fderiv_eq.trans (congrFun (fderiv_const _) x)
  rw [fderiv_comp x (analyticAt_values _ _).differentiableAt hg.differentiableAt] at hd
  have hv := DFunLike.congr_fun hd v
  rw [ContinuousLinearMap.comp_apply,fderiv_values] at hv
  rw [← (vertical_dimensions hsum hx hr).2.2]
  exact ⟨⟨_,hv⟩,rfl⟩

end NcCubic.Paper.Integrals
