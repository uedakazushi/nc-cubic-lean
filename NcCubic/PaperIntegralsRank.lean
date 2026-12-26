/- Rank, the regular locus and the precise relation of the two families
of fibres. A fibre over the sum-zero base is already contained in X. -/
module
public import NcCubic.PaperIntegralsTopology

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module
variable {k m : ℕ}

theorem grad_smul {F : Poly k m} (hF : F.IsHomogeneous 3)
    (x : Space k m) (a : ℂ) (s : Fin k) :
    grad F (a • x) s = a^2 • grad F x s := by
  funext i
  have hp : (pderiv (.inl (s,i)) F).IsHomogeneous 2 := hF.pderiv
  change eval (a • x) (pderiv (.inl (s,i)) F) = a^2 * eval x (pderiv (.inl (s,i)) F)
  exact homogeneous_eval hp a x

theorem sharp_smul {F : Poly k m} (hF : F.IsHomogeneous 3) (x : Space k m) (a : ℂ)
    (φ : Dual ℂ (Space k m)) :
    sharp m (grad F (a • x)) φ = a^2 • sharp m (grad F x) φ := by
  obtain ⟨u,rfl⟩ := (dotProductEquiv ℂ _).surjective φ
  rw [sharp_form,sharp_form]
  funext j
  rcases j with ⟨s,i⟩ | i
  · simp only [extend,Sum.elim_inl,grad_smul hF,map_smul,LinearMap.smul_apply,Pi.smul_apply]
  · change (0:ℂ) = a^2 • (0:ℂ)
    rw [smul_zero]

theorem rank_smul {F : Poly k m} (hF : F.IsHomogeneous 3)
    (x : Space k m) (hx : x ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    finrank ℂ (ambientSharp F (a • x)).range = finrank ℂ (ambientSharp F x).range := by
  classical
  have he : a • x ∈ (sharp m (grad F (a • x))).range ↔ x ∈ (sharp m (grad F x)).range := by
    constructor
    · rintro ⟨φ,hφ⟩
      refine ⟨a • φ,?_⟩
      rw [sharp_smul hF,sq,mul_smul] at hφ
      rw [map_smul]
      exact smul_right_injective _ ha hφ
    · rintro ⟨φ,hφ⟩
      refine ⟨a⁻¹ • φ,?_⟩
      rw [sharp_smul hF,map_smul,hφ,sq,mul_smul,smul_inv_smul₀ ha]
  rw [ambientSharp,ambientSharp,rank_projective _ (smul_ne_zero ha hx),rank_projective _ hx]
  simp only [he,grad_smul hF,ne_eq,smul_eq_zero,not_or,pow_ne_zero 2 ha,not_false_eq_true,
    true_and]

def rankAt (F : Poly k m) (p : Point k m) := finrank ℂ (ambientSharp F p.rep).range

theorem rankAt_mk {F : Poly k m} (hF : F.IsHomogeneous 3)
    (x : Space k m) (hx : x ≠ 0) :
    rankAt F (Projectivization.mk ℂ x hx) = finrank ℂ (ambientSharp F x).range := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) x hx
  rw [rankAt,← ha]
  exact rank_smul hF x hx a.ne_zero

theorem regular_iff {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) (x : Space k m) :
    RegularAt F x ↔ (∀ s, grad F x s ≠ 0) ∧ values (system f) x ≠ 0 := by
  unfold RegularAt
  exact and_congr_right (fun h => not_congr (radial_iff_base hsum hf x h))

theorem eventually_regular {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    {x : Space k m} (hr : RegularAt F x) : ∀ᶠ y in 𝓝 x, RegularAt F y := by
  have h := (regular_iff hsum hf x).mp hr
  have hg (s : Fin k) : ∀ᶠ y in 𝓝 x, grad F y s ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (h.1 s)
    let q : Poly k m := pderiv (.inl (s,i)) F
    have hq : eval x q ≠ 0 := hi
    filter_upwards [(analyticAt_eval q x).continuousAt.eventually_ne hq] with y hy
    exact fun hy0 => hy (congrFun hy0 i)
  filter_upwards [eventually_all.mpr hg,
    (analyticAt_values (system f) x).continuousAt.eventually_ne h.2] with y hy hv
  exact (regular_iff hsum hf y).mpr ⟨hy,hv⟩

/-- The maximal-rank part of the actual fibre, in projective space. -/
def ambientFibre (F : Poly k m) (f : Potentials k m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (b : WeightedSpace k m) : Set (Point k m) :=
  {p | projectiveMap (system f) (weight_system hf) p = some b ∧ rankAt F p = 2*k}

def cubicFibre (F : Poly (k+1) m) (f : Potentials (k+1) m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (b : WeightedSpace k m) : Set (Point (k+1) m) :=
  {p | eval p.rep F = 0 ∧ projectiveMap (truncated f) (weight_truncated hf) p = some b ∧
    finrank ℂ (restrictedSharp F p.rep).range = 2*(k+1)}

theorem cubicFibre_eq {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (b : WeightedSpace k m) :
    cubicFibre F f hf b = ambientFibre F f hf (embedBase k m b) := by
  ext p
  have he : eval p.rep F = 0 →
      (projectiveMap (truncated f) (weight_truncated hf) p).map (embedBase k m) =
        projectiveMap (system f) (weight_system hf) p := by
    intro h
    simpa only [Projectivization.mk_rep] using base_on_cubic hsum hf p.rep h p.rep_nonzero
  change (_ ∧ _ ∧ _) ↔ _ ∧ _
  rw [restricted_rank]
  constructor
  · rintro ⟨hx,hp,hr⟩
    exact ⟨(he hx).symm.trans (by rw [hp];rfl),hr⟩
  · rintro ⟨hp,hr⟩
    have hs : partialPoint (values (system f) p.rep) = some (embedBase k m b) := by
      rw [← projectiveMap_mk _ (weight_system hf) _ p.rep_nonzero,Projectivization.mk_rep,hp]
    have hx : eval p.rep F = 0 := by
      by_cases h : values (system f) p.rep = 0
      · rw [h,partialPoint_zero] at hs
        cases hs
      rw [partialPoint_of_ne h,Option.some.injEq] at hs
      exact (sumActive_values hsum p.rep).symm.trans ((embedBase_range _ h).mp ⟨b,hs.symm⟩)
    refine ⟨hx,?_,hr⟩
    rw [← he hx] at hp
    cases hg : projectiveMap (truncated f) (weight_truncated hf) p with
    | none => rw [hg] at hp; cases hp
    | some c =>
      rw [hg,Option.map_some,Option.some.injEq] at hp
      exact congrArg some (embedBase_injective hp)

end NcCubic.Paper.Integrals
