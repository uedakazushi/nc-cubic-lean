/- The rank condition with index at least the number of blocks is the
whole projective cubic, with its scheme structure. -/
module
public import NcCubic.JoinImmersion

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial AlgebraicGeometry CategoryTheory BlockRank
open Degeneracy (equations equation ambientIdeal cubicIdeal Isolated)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m j n : ℕ} {F : Poly k m}

theorem full (hF : F.IsHomogeneous 3) (hj : k ≤ j) :
    rankIdeal hF j = cubicIdeal hF := by
  have he : equations F (j+1) ≤ RingHom.ker (RingHom.id _) := by
    rw [Degeneracy.equations_le, Degeneracy.conditions_succ]
    refine ⟨fun _ I hI hc _ => ?_, fun t _ I hI hc _ => ?_, fun t ht I hI hc _ => ?_⟩
    · have := Finset.card_le_card hI
      simp only [Finset.card_univ,Fintype.card_fin] at this
      omega
    · have := Finset.card_le_card (hI.trans (Finset.erase_subset _ _))
      simp only [Finset.card_univ,Fintype.card_fin] at this
      omega
    · have := (Finset.card_le_card hI).trans_lt (Finset.card_erase_lt_of_mem ht)
      simp only [Finset.card_univ,Fintype.card_fin] at this
      omega
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top Degeneracy.chart Degeneracy.cover
  intro a
  change (cubicIdeal hF).ideal (Degeneracy.chart a) ⊔ (ambientIdeal hF (j+1)).ideal
    (Degeneracy.chart a) = _
  rw [sup_eq_left,ambientIdeal,Degeneracy.cut_test]
  exact he.trans fun p hp => by
    have e : p = 0 := hp
    rw [e]
    exact zero_mem _

theorem dim_cubic (hF : F.IsHomogeneous 3) (hs : Isolated F) (hn : 3 ≤ n)
    (he : n+2 = 3*k+m) :
    topologicalKrullDim (cubicIdeal hF).subscheme = n := by
  let I := Degeneracy.homogeneousSpan (fun _ : Unit => F) (fun _ => hF)
  have hI : I.toIdeal = Ideal.span {F} := by
    change Ideal.span (Set.range fun _ : Unit => F) = _
    simp
  have hsize : Nat.card (BlockIndex k m) = n+2 := by
    simp [BlockIndex,Nat.card_eq_fintype_card,he,Nat.mul_comm]
  have hp := CubicLocus.prime_cubic (by rw [← Nat.card_eq_fintype_card,hsize]; omega) hF hs
  have hprime : I.toIdeal.IsPrime := by
    rw [hI]
    exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd : ringKrullDim (Poly k m ⧸ I.toIdeal) = ↑(n+1) := by
    rw [hI]
    exact Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton ℂ _ hsize F
      hp.ne_zero hp.not_isUnit
  have hv (a : BlockIndex k m) : X a - 1 ∉ I.toIdeal := by
    rw [hI,Ideal.mem_span_singleton]
    rintro ⟨v,hv⟩
    have hz := congrArg (aeval (0 : BlockIndex k m → ℂ)) hv
    rw [map_mul, origin_zero (by decide) hF, zero_mul] at hz
    simp at hz
  have hl : I.toIdeal.height < Nat.card (BlockIndex k m) := by
    rw [hI,hsize]
    refine lt_of_le_of_lt (Ideal.height_span_singleton_le_one hp.not_isUnit) ?_
    exact_mod_cast (show 1 < n+2 by omega)
  have hker : (cubicIdeal hF).subschemeι.ker = (inclusion I).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    rfl
  let e := IsClosedImmersion.lift (cubicIdeal hF).subschemeι (inclusion I) hker.le
  have : IsIso e := IsClosedImmersion.isIso_lift _ _ hker
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.homeomorph.isHomeomorph).symm.trans
    (proj_dimension I hd hv hl)

end NcCubic.Join
