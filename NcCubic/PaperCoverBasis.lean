/- A homogeneous basis of the special fiber lifts to a relative basis. -/
module
public import NcCubic.PaperCoverGeneration
public import NcCubic.PaperCoverComparison

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ τ E : Type*} [Field K]

/-- The vector space of a quotient is spanned by classes of homogeneous polynomials.
Select a basis of such classes, reindexed by the prescribed index type. -/
theorem homogeneous_basis (J : Ideal (MvPolynomial σ K))
    (B : Module.Basis E K (MvPolynomial σ K ⧸ J)) :
    ∃ (b : E → MvPolynomial σ K) (B' : Module.Basis E K (MvPolynomial σ K ⧸ J)),
      (∀ e, ∃ d, (b e).IsHomogeneous d) ∧ ∀ e, B' e = Ideal.Quotient.mk J (b e) := by
  let H := { p : MvPolynomial σ K // ∃ d, p.IsHomogeneous d }
  let v : H → MvPolynomial σ K ⧸ J := fun p => Ideal.Quotient.mk J p
  have hs : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_homogeneousComponent p, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨⟨_, i, homogeneousComponent_isHomogeneous i p⟩, rfl⟩
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' K v
  let b := Module.Basis.mk hli (hspan.symm ▸ hs)
  let e := b.indexEquiv B
  refine ⟨fun i => (a (e.symm i)).1, b.reindex e, fun i => (a (e.symm i)).2, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.mk_apply _ _ _

variable (u : τ → σ)

def parameterMap (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial τ K →+* (MvPolynomial σ K ⧸ I) :=
  (Ideal.Quotient.mk I).comp (rename u).toRingHom

/-- A free basis over the parameters, represented by homogeneous polynomials. -/
def HasParameterBasis (I : Ideal (MvPolynomial σ K)) (E : Type*) : Prop :=
  let _ := (parameterMap u I).toAlgebra
  ∃ (b : E → MvPolynomial σ K)
    (B : Module.Basis E (MvPolynomial τ K) (MvPolynomial σ K ⧸ I)),
      (∀ e, ∃ d, (b e).IsHomogeneous d) ∧ ∀ e, B e = Ideal.Quotient.mk I (b e)

variable [Fintype E]

theorem combination_constant (J : Ideal (MvPolynomial σ K)) (b : E → MvPolynomial σ K)
    (c : E → K) :
    Ideal.Quotient.mk J (combination (rename u).toRingHom b (fun e => C (c e))) =
      ∑ e, c e • Ideal.Quotient.mk J (b e) := by
  change Ideal.Quotient.mkₐ K J _ = _
  rw [combination, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, ← MvPolynomial.smul_eq_C_mul,
    map_smul]
  rfl

theorem combination_parameter (I : Ideal (MvPolynomial σ K)) (b : E → MvPolynomial σ K)
    (c : E → MvPolynomial τ K) :
    let _ := (parameterMap u I).toAlgebra
    Ideal.Quotient.mk I (combination (rename u).toRingHom b c) =
      ∑ e, c e • Ideal.Quotient.mk I (b e) := by
  let _ := (parameterMap u I).toAlgebra
  rw [combination, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul, Algebra.smul_def]
  rfl

variable [Fintype τ]

theorem lift_basis (rs : List (MvPolynomial σ K))
    (hI : (Ideal.ofList rs).IsHomogeneous (homogeneousSubmodule σ K))
    (l : List τ) (hl : ∀ i, i ∈ l)
    (hr : IsWeaklyRegular (MvPolynomial σ K) (rs ++ l.map (fun i => X (u i))))
    (B : Module.Basis E K (MvPolynomial σ K ⧸
      (Ideal.ofList rs ⊔ Ideal.span (Set.range (fun i => X (u i)))))) :
    HasParameterBasis u (Ideal.ofList rs) E := by
  let I := Ideal.ofList rs
  let J := I ⊔ Ideal.span (Set.range (fun i => X (u i)))
  let φ := (rename u (R := K)).toRingHom
  obtain ⟨b,B',hb,hB⟩ := homogeneous_basis J B
  have hgen (p : MvPolynomial σ K) : ∃ c : E → K, p - ∑ e, C (c e) * b e ∈ J := by
    let c := B'.equivFun (Ideal.Quotient.mk J p)
    refine ⟨c, ?_⟩
    have he := B'.sum_equivFun (Ideal.Quotient.mk J p)
    simp_rw [hB] at he
    rw [← Ideal.Quotient.eq, ← he, ← combination_constant u J b]
    simp [combination, c]
  have hreg : IsWeaklyRegular (MvPolynomial σ K) (rs ++ l.map (fun i => φ (X i))) := by
    simpa [φ] using hr
  have hJ : Ideal.ofList (rs ++ l.map (fun i => φ (X i))) = J := by
    rw [Ideal.ofList_append]
    congr 1
    unfold Ideal.ofList
    congr 1
    ext x
    simp [Set.mem_range, hl, φ]
  have hind (c : E → K) (hc : combination φ b (fun e => C (c e)) ∈
      Ideal.ofList (rs ++ l.map (fun i => φ (X i)))) : c = 0 := by
    rw [hJ, ← Ideal.Quotient.eq_zero_iff_mem, combination_constant] at hc
    funext e
    exact Fintype.linearIndependent_iff.mp B'.linearIndependent c (by simpa only [hB]) e
  let _ := (parameterMap u I).toAlgebra
  let v := fun e => Ideal.Quotient.mk I (b e)
  have hli : LinearIndependent (MvPolynomial τ K) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc e
    have hm : combination φ b c ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      ((combination_parameter u I b c).trans hc)
    exact congrFun (independent φ b l hl rs hreg hind c hm) e
  have hsp : ⊤ ≤ Submodule.span (MvPolynomial τ K) (Set.range v) := by
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c,hc⟩ := generate u b I hI hb hgen p
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨c, (combination_parameter u I b c).symm.trans (Ideal.Quotient.eq.mpr hc).symm⟩
  exact ⟨b, Module.Basis.mk hli hsp, hb, Module.Basis.mk_apply hli hsp⟩

end NcCubic.Paper.CriticalCover
