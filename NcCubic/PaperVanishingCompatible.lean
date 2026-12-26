/- Compatible tuples of first-order points on the affine overlaps. -/
module

public import NcCubic.PaperVanishingOverlap

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open TrivSqZeroExt

structure Compatible {A B : Type} [CommRing A] [CommRing B] {k : ℂ →+* A}
    {l : ℂ →+* B} {p : ℕ} (P : Probe k p) (Q : Probe l p) (ρ : A →+* B) : Prop where
  ev : ∀ f, Q.ev (ρ f) = P.ev f
  jets : ∀ j f, Q.jet j (ρ f) = P.jet j f

namespace Variety
variable {r n p : ℕ} {Z : Variety r n}

theorem compatible (u : Z.Args p) (a b : Idx r) (ha : u.x.coord a ≠ 0) (hb : u.x.coord b ≠ 0) :
    ∃ Q : Probe (coeff Z.proj (Z.overlap a b)) p,
      Compatible (probe u a ha) Q (res (Z.left a b)) ∧
      Compatible (probe u b hb) Q (res (Z.right a b)) := by
  let P := probe u a ha
  let W := Z.overlap a b
  have hu := (show IsUnit (P.ev (Z.ratio a b)) from by
    rw [isUnit_iff_ne_zero]
    change cEv u.x a ha _ ≠ 0
    rw [cEv_ratio]
    exact div_ne_zero hb ha)
  obtain ⟨ev,he,huniq⟩ := Z.extend_chart a b P.ev hu
  choose jet hj using fun i => (Z.extend_chart a b (P.jet i)
    (cJet_unit u.x a ha (u.mem i) b hb)).exists
  have hs (i : Fin p) (f : Γ₀ W) : (jet i f).fst = ev f := by
    have h : (fstHom ℂ ℂ ℂ).toRingHom.comp (jet i) = ev := by
      apply huniq
      intro t
      exact (congrArg fst (hj i t)).trans (P.first i t)
    exact DFunLike.congr_fun h f
  have hc (z : ℂ) : ev (coeff Z.proj W z) = z := by
    rw [coeff,← res_coeff Z.proj (Z.left a b),he]
    exact P.coeff z
  have ht (i : Fin p) (z : ℂ) : jet i (coeff Z.proj W z) = inl z := by
    rw [coeff,← res_coeff Z.proj (Z.left a b),hj]
    exact P.scalars i z
  refine ⟨⟨ev,jet,hc,ht,hs⟩,⟨he,hj⟩,?_,?_⟩
  · have h0 := (tangent u.x).zero_mem
    obtain ⟨j,hj⟩ := (Z.extend_chart a b _ (cJet_unit u.x a ha h0 b hb)).exists
    have h : (fstHom ℂ ℂ ℂ).toRingHom.comp j = ev := by
      apply huniq
      intro t
      exact (congrArg fst (hj t)).trans (cJet_fst u.x a ha h0 t)
    intro t
    change ev _ = cEv u.x b hb _
    rw [← h]
    exact (congrArg fst (jet_right a b u.x ha hb h0 j hj t)).trans (cJet_fst u.x b hb h0 t)
  · intro i t
    exact jet_right a b u.x ha hb (u.mem i) (jet i) (hj i) t

end Variety
end NcCubic.Paper.LowTwist
