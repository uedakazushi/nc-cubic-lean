/- Exact order on the affine cone. First set the transverse coordinates
to zero to eliminate the multiplier of F. Then keep those coordinates
as variables over the residue domain of a prime on E_s. -/
module

public import NcCubic.PaperEllipticOrder

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {g : Forms} (hg : ResidualZero.FixedSmooth g) {s t : Fin 2}
  (P : Ideal S)

def expand (t : Fin 2) : S →ₐ[ℂ] Triple (S ⧸ P) :=
  aeval (fun a => Sum.elim (fun p => if p.1 = t then X p.2 else C (Ideal.Quotient.mk P (X a)))
    Fin.elim0 a)

theorem expand_constant (ht : transverse t ≤ P) (p : S) :
    constantCoeff (expand P t p) = Ideal.Quotient.mk P p := by
  have he : constantCoeff.comp (expand P t).toRingHom = Ideal.Quotient.mk P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,expand,aeval_C]
      change constantCoeff (C (Ideal.Quotient.mk P (C c))) = _
      simp
    · rintro (⟨u,i⟩|j)
      · by_cases h : u = t
        · subst u
          have hm : Ideal.Quotient.mk P (X (.inl (t,i))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (ht (Ideal.subset_span ⟨i,rfl⟩))
          simp [expand,hm]
        · simp [expand,h]
      · exact Fin.elim0 j
  exact DFunLike.congr_fun he p

theorem expand_term (g : Forms) (t : Fin 2) :
    expand P t (term g t) = map (algebraMap ℂ (S ⧸ P)) (g t) := by
  have he : (expand P t).toRingHom.comp (rename (slot t)).toRingHom =
      map (algebraMap ℂ (S ⧸ P)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        rename_C,expand,aeval_C,map_C]
      rfl
    · intro i
      simp [expand,slot]
  exact DFunLike.congr_fun he _

theorem expand_other (g : Forms) (hst : s ≠ t) :
    expand P t (term g s) = C (Ideal.Quotient.mk P (term g s)) := by
  have he : (expand P t).toRingHom.comp (rename (slot s)).toRingHom =
      (C.comp (Ideal.Quotient.mk P)).comp (rename (slot s)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        rename_C,expand,aeval_C]
      rfl
    · intro i
      simp [expand,slot,hst]
  exact DFunLike.congr_fun he _

theorem expand_map (t : Fin 2) :
    (transverse t).map (expand P t).toRingHom = varIdeal (S ⧸ P) := by
  rw [transverse,Ideal.map_span,← Set.range_comp]
  simp [varIdeal,Function.comp_def,expand,slot]

theorem plane_zero (hst : s ≠ t) (p : S) (hp : p ∈ transverse t) : planeMap s p = 0 := by
  have he : transverse t ≤ RingHom.ker (planeMap s) := by
    rw [transverse,Ideal.span_le,Set.range_subset_iff]
    simp [planeMap,slot,hst.symm]
  exact he hp

include hg in
theorem multiplier_zero (hst : s ≠ t) (u v : S)
    (h : u * term g t - v * equation g ∈ transverse t ^ 4) : planeMap s v = 0 := by
  have hp := plane_zero hst _ ((Ideal.pow_le_self (by decide : (4 : ℕ) ≠ 0)) h)
  rw [map_sub,map_mul,map_mul,equation_sum g hst,map_add,planeMap_term,planeMap_other hg hst,
    mul_zero,add_zero,zero_sub,neg_eq_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_right (ternary_prime hg s).ne_zero

include hg in
theorem plane_kernel (s : Fin 2) : RingHom.ker (planeMap s) ≤ (axis hg s).toIdeal := by
  let φ := Ideal.Quotient.mk (axis hg s).toIdeal
  have hk := (axis_iff hg s φ).mp (by rw [show RingHom.ker φ = _ from Ideal.mk_ker])
  have he : (φ.comp (rename (slot s)).toRingHom).comp (planeMap s).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [planeMap]
    · rintro (⟨r,i⟩|j)
      · by_cases hr : r = s
        · subst r
          simp [planeMap,slot]
        · simpa [planeMap,hr,slot] using (hk.2 r hr i).symm
      · exact Fin.elim0 j
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ p = 0
  rw [← he,RingHom.comp_apply,show (planeMap s).toRingHom p = 0 from hp,map_zero]

variable [P.IsPrime]

theorem exact_order (hst : s ≠ t) (hp : (axis hg s).toIdeal ≤ P) (u : S)
    (hu : u * term g t ∈ (cubic hg).toIdeal ⊔ (axis hg s).toIdeal ^ 4) : u ∈ P := by
  have ht := (axis_iff hg s (Ideal.Quotient.mk P)).mp (by rwa [Ideal.mk_ker])
  have hp' := hp
  rw [axis_span hg hst,sup_le_iff] at hp'
  rw [axis_span hg hst,sup_power,Submodule.mem_sup] at hu
  obtain ⟨p,hp₁,w,hw,he⟩ := hu
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp (show p ∈ Ideal.span {equation g} from hp₁)
  have hm : u * term g t - v * equation g ∈ transverse t ^ 4 := by
    rwa [← he,mul_comm v,add_sub_cancel_left]
  have hv := multiplier_zero hg hst u v hm
  have hv' : Ideal.Quotient.mk P v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hp (plane_kernel hg s hv))
  have hb := Ideal.mem_map_of_mem (expand P t).toRingHom hm
  rw [Ideal.map_pow,expand_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_sub,map_mul,map_mul,equation_sum g hst,map_add,expand_other P g hst,ht.1,
    map_zero,zero_add,← sub_mul,expand_term] at hb
  have hn : map (algebraMap ℂ (S ⧸ P)) (g t) ≠ 0 := by
    intro e
    apply (ternary_prime hg t).ne_zero
    exact map_injective _ (algebraMap ℂ (S ⧸ P)).injective (e.trans (map_zero _).symm)
  have hz := coefficient_zero _ _ ((ternary_degree hg t).map _) hn hb
  rw [map_sub,expand_constant P hp'.2,expand_constant P hp'.2,hv',sub_zero] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

end NcCubic.Paper.Split
