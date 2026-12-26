/- The individual affine Grassmann cones. Their reduced defining
ideals are the kernels of the maps defined by all three-row minors
on a coordinate subspace. -/
module
public import NcCubic.PaperFermatClosed

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open MvPolynomial
open JacobiEquations (parametersEquiv)

variable {N : ℕ} (ρ : Partition N) (B : Part ρ)

def grassmannMap : Param N →ₐ[ℂ] FrameAlgebra N :=
  volume (mask ρ B (genericFrame N))

def grassmannIdeal : Ideal (Param N) := RingHom.ker (grassmannMap ρ B).toRingHom

abbrev Grassmann := Param N ⧸ grassmannIdeal ρ B

instance : (grassmannIdeal ρ B).IsPrime := RingHom.ker_isPrime _

theorem grassmann_in {i : Triple N} (h : Inside ρ B i) :
    grassmannMap ρ B (u i) = plucker (genericFrame N) i := by
  rw [grassmannMap,volume_u,mask_in ρ B _ h]

theorem grassmann_out {i : Triple N} (h : ¬Inside ρ B i) :
    u i ∈ grassmannIdeal ρ B := by
  change grassmannMap ρ B (u i) = 0
  rw [grassmannMap,volume_u,mask_out ρ B _ h]

theorem relation_grassmann (i j : Triple N) : relation i j ∈ grassmannIdeal ρ B := by
  change grassmannMap ρ B (relation i j) = 0
  rw [relation_eval]
  simp only [grassmannMap,volume_u,cramer_plucker,sub_self]

theorem grassmann_eval {R : Type*} [CommRing R] [Algebra ℂ R] (v : Frame N R) :
    (aeval (Function.uncurry v)).comp (grassmannMap ρ B) = volume (mask ρ B v) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply, grassmannMap, volume_u, volume_u]
  change (aeval (Function.uncurry v)).toRingHom _ = _
  rw [map_plucker]
  apply plucker_congr
  intro a b
  by_cases hh : owner ρ (i b) = B <;> simp [mask,genericFrame,hh]

theorem grassmann_le {R : Type*} [CommRing R] [Algebra ℂ R] (v : Frame N R) :
    grassmannIdeal ρ B ≤ RingHom.ker (volume (mask ρ B v)).toRingHom := by
  intro x hx
  change grassmannMap ρ B x = 0 at hx
  change volume (mask ρ B v) x = 0
  rw [← grassmann_eval,AlgHom.comp_apply,hx,map_zero]

def grassmannPoint (v : Frame N ℂ) : Grassmann ρ B →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (grassmannIdeal ρ B) (volume (mask ρ B v))
    (fun _ hp => grassmann_le ρ B v hp)

theorem grassmann_separated (a : Grassmann ρ B) (h : ∀ v, grassmannPoint ρ B v a = 0) : a = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change grassmannMap ρ B p = 0
  apply MvPolynomial.funext
  intro w
  have he : volume (mask ρ B (Function.curry w)) p = 0 := h _
  rw [← grassmann_eval,AlgHom.comp_apply,Function.uncurry_curry,aeval_eq_eval] at he
  rw [map_zero]
  exact he

/-- The coordinate subspace V_B. -/
def coordinateSpace (K : Type*) [Field K] : Submodule K (Fin N → K) where
  carrier := {v | ∀ i ∉ B.val, v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro a b ha hb i hi
    exact (congrArg₂ (· + ·) (ha i hi) (hb i hi)).trans (add_zero _)
  smul_mem' := by
    intro c a ha i hi
    exact smul_eq_zero_of_right c (ha i hi)

theorem mask_mem {K : Type*} [Field K] (v : Frame N K) (a : Fin 3) :
    mask ρ B v a ∈ coordinateSpace ρ B K := by
  intro i hi
  exact ite_eq_right (mt (owner_eq_iff ρ).mp hi)

theorem grassmann_iff {K : Type*} [Field K] [Algebra ℂ K] (x : Param N →ₐ[ℂ] K) :
    grassmannIdeal ρ B ≤ RingHom.ker x.toRingHom ↔
      ∃ v : Frame N K, (∀ a, v a ∈ coordinateSpace ρ B K) ∧
        parametersEquiv N ℂ K x = exteriorPower.ιMulti K 3 v := by
  constructor
  · intro h
    have hv : ∃ v : Frame N K, ∀ i, plucker v i = x (u i) := by
      by_cases hn : ∃ j, x (u j) ≠ 0
      · obtain ⟨j,hj⟩ := hn
        exact ⟨patch x j,fun i => patch_plucker _ _ _ hj (h (relation_grassmann ρ B j i))⟩
      · push Not at hn
        exact ⟨0,fun i => (plucker_zero_column _ _ 0 (fun _ => rfl)).trans (hn i).symm⟩
    obtain ⟨v,hv⟩ := hv
    refine ⟨mask ρ B v,mask_mem ρ B v,?_⟩
    rw [← Equiv.eq_symm_apply]
    change x = volume _
    apply algHom_ext
    intro i
    rw [volume_u]
    by_cases hi : Inside ρ B i
    · rw [mask_in ρ B v hi,hv]
    · rw [mask_out ρ B v hi]
      exact h (grassmann_out ρ B hi)
  · rintro ⟨v,hv,he⟩
    have hm : mask ρ B v = v := by
      funext a i
      by_cases hi : owner ρ i = B
      · simp [mask,hi]
      · exact (ite_eq_right hi).trans (hv a i (mt (owner_eq_iff ρ).mpr hi)).symm
    rw [← Equiv.eq_symm_apply] at he
    rw [he,← hm]
    exact grassmann_le ρ B v

end NcCubic.Paper.Fermat
