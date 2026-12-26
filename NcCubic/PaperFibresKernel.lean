/- Surjectivity and kernels on the two projective tangent spaces. -/
module
public import NcCubic.PaperFibresDifferential
public import NcCubic.PaperLogRestriction

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial Module
variable {k m K M : ℕ} {I : Type}

theorem rank_iff_regular {F : Poly k m} (hk : 0 < k) {x : Space k m} (hx : x ≠ 0) :
    finrank ℂ (ambientSharp F x).range = 2*k ↔ RegularAt F x := by
  classical
  refine ⟨?_,fun h => (regular_ranks hx h).2⟩
  rw [ambientSharp,rank_projective _ hx]
  intro h
  have hc := Finset.card_filter_le Finset.univ (fun s => grad F x s ≠ 0)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  by_cases he : x ∈ (sharp m (grad F x)).range
  · rw [ite_eq_left he] at h
    omega
  rw [ite_eq_right he] at h
  refine ⟨?_,he⟩
  have hh : (Finset.univ.filter (fun s => grad F x s ≠ 0)).card =
      (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  simpa using Finset.card_filter_eq_iff.mp hh

theorem space_dim : finrank ℂ (Space k m) = 3*k+m := by
  simp [Space,BlockIndex,mul_comm]

theorem ambient_dim (x : Space k m) (hx : x ≠ 0) :
    finrank ℂ (ProjectiveTangent x) + 1 = 3*k+m := by
  have h := (ℂ ∙ x).finrank_quotient_add_finrank
  rwa [finrank_span_singleton hx,space_dim] at h

theorem tangent_dim {F : Poly k m} (hF : F.IsHomogeneous 3) (x : Space k m) (hx : x ≠ 0)
    (hz : eval x F = 0) (hn : differential F x ≠ 0) :
    finrank ℂ (tangent F x) + 2 = 3*k+m := by
  have hd := Dual.finrank_ker_add_one_of_ne_zero hn
  rw [space_dim] at hd
  have hr := ProjectiveRank.rank_mkQ_comp (differential F x).ker.subtype (ℂ ∙ x)
  rw [LinearMap.range_comp,Submodule.range_subtype,inf_eq_right.mpr (euler_tangent hF hz),
    finrank_span_singleton hx] at hr
  unfold tangent
  omega

namespace Chart
variable (C : Chart k m I)

include C in
theorem dim [Fintype I] : Fintype.card I + 1 = m+k := by
  have hh := Fintype.card_congr C.e
  simp [Base] at hh
  omega

def projectiveDifferential (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (h : eval x (p C.pivot) ≠ 0) :
    ProjectiveTangent x →ₗ[ℂ] (I → ℂ) :=
  (ℂ ∙ x).liftQ (C.dAffine p x) (by
    rw [Submodule.span_singleton_le_iff_mem]
    exact C.dAffine_radial hp x h)

theorem projectiveDifferential_mk (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (h : eval x (p C.pivot) ≠ 0) (v : Space K M) :
    C.projectiveDifferential p hp x h ((ℂ ∙ x).mkQ v) = C.dAffine p x v := rfl

def restrictedDifferential (F : Poly K M) (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (h : eval x (p C.pivot) ≠ 0) :
    tangent F x →ₗ[ℂ] (I → ℂ) :=
  (C.projectiveDifferential p hp x h).comp (tangent F x).subtype

theorem restrictedDifferential_mk (F : Poly K M) (p : Base k m → Poly K M) (hp : Graded p)
    (x : Space K M) (h : eval x (p C.pivot) ≠ 0) (v : Space K M) (hv : differential F x v = 0) :
    C.restrictedDifferential F p hp x h (tangentClass F x v hv) = C.dAffine p x v := rfl

theorem ambient_ker_le {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) (x : Space k m)
    (h : eval x (system f C.pivot) ≠ 0) :
    (ambientSharp F x).range ≤
      (C.projectiveDifferential (system f) (weight_system hf) x h).ker := by
  rintro _ ⟨φ,rfl⟩
  let v := sharp m (grad F x) ((ℂ ∙ x).mkQ.dualMap φ)
  have hv : dvalues (system f) x v = 0 := sharp_le_ker hsum x ⟨_,rfl⟩
  change C.dRatios _ (dvalues _ _ v) = 0
  rw [hv,map_zero]

theorem restricted_ker_le {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) (x : Space (k+1) m)
    (h : eval x (truncated f C.pivot) ≠ 0) :
    (restrictedSharp F x).range ≤
      (C.restrictedDifferential F (truncated f) (weight_truncated hf) x h).ker := by
  rintro _ ⟨φ,rfl⟩
  let v := sharp m (grad F x) ((ℂ ∙ x).mkQ.dualMap (Subspace.dualLift (tangent F x) φ))
  have hv : dvalues (system f) x v = 0 := sharp_le_ker hsum x ⟨_,rfl⟩
  change C.dRatios _ (dvalues (truncated f) x v) = 0
  rw [← truncated_dvalues,hv,show forgetLast (0 : Values (k+1) m) = 0 from rfl,map_zero]

variable [Fintype I]

theorem ambient_kernel {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) (x : Space k m)
    (hx : x ≠ 0) (hr : RegularAt F x) (h : eval x (system f C.pivot) ≠ 0) :
    let D := C.projectiveDifferential (system f) (weight_system hf) x h
    Function.Surjective D ∧ (ambientSharp F x).range = D.ker := by
  intro D
  have hs : Function.Surjective D := by
    intro y
    obtain ⟨z,hz⟩ := C.dRatios_surjective (z := values (system f) x) h y
    obtain ⟨v,rfl⟩ := dvalues_surjective hsum x hr.1 z
    exact ⟨(ℂ ∙ x).mkQ v,hz⟩
  refine ⟨hs,Submodule.eq_of_le_of_finrank_le (C.ambient_ker_le hsum hf x h) ?_⟩
  have hd := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi] at hd
  have ha := ambient_dim x hx
  have hb := C.dim
  change finrank ℂ D.ker ≤ _
  rw [ambientSharp,(regular_ranks hx hr).2]
  omega

theorem restricted_kernel {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (x : Space (k+1) m) (hx : x ≠ 0)
    (hz : eval x F = 0) (hn : differential F x ≠ 0) (hr : RegularAt F x)
    (h : eval x (truncated f C.pivot) ≠ 0) :
    let D := C.restrictedDifferential F (truncated f) (weight_truncated hf) x h
    Function.Surjective D ∧ (restrictedSharp F x).range = D.ker := by
  intro D
  have hs : Function.Surjective D := by
    intro y
    obtain ⟨z,hz⟩ := C.dRatios_surjective (z := values (truncated f) x) h y
    obtain ⟨v,hv,rfl⟩ := truncated_surjective hsum x hr.1 z
    exact ⟨tangentClass F x v hv,hz⟩
  refine ⟨hs,Submodule.eq_of_le_of_finrank_le (C.restricted_ker_le hsum hf x h) ?_⟩
  have hd := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi] at hd
  have ha := tangent_dim hF x hx hz hn
  have hb := C.dim
  change finrank ℂ D.ker ≤ _
  rw [restricted_rank,ambientSharp,(regular_ranks hx hr).2]
  omega

end Chart
end NcCubic.Paper.Fibres
