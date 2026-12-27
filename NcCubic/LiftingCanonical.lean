/- Positive dimension and the sign convention determine the
obstruction picture without any choice of a lift or a splitting. -/
module
public import NcCubic.LiftingDimension
public import NcCubic.PaperLifting

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry
attribute [local instance] secAlg
set_option maxHeartbeats 600000

variable {n d : ℕ} (I : (P n).IdealSheafData)
  [Smooth (projection I)] [Nonempty I.subscheme] (hd : Positive I)
  {q : ℕ} (hq : 1 ≤ q)

/-- With the negative connecting homomorphism fixed, the values of
the thickening on the connected components characterize this
isomorphism, even when the centre is disconnected. -/
theorem unique_obstructionIso :
    ∃! e : idealH1 (I^q) ≃ₗ[ℂ] Classes I, ∀ t : Sec (I^q),
      e (-(connecting (I^q) t)) = classOf I (valuesEquiv I q hq hd t) := by
  refine ⟨obstructionIso I hd q hq,sign I hd q hq,fun e he => ?_⟩
  apply LinearEquiv.ext
  intro a
  obtain ⟨t,ht⟩ := connecting_surj (I^q) (dim_pos I hd) (-a)
  rw [← neg_neg a,← ht,he,sign]

variable {F : A0 n d} (hn : F ≠ 0) (hi : Inside I F)
  [Smooth (projection (Xeq F))]

include hn hi in
/-- The correction formula determines the linear obstruction map. -/
theorem unique_delta :
    ∃! e : onSections I F (q+1) →ₗ[ℂ] Classes I,
      ∀ (s : onSections I F (q+1)) (h : A0 n d) t,
        restriction F h = s.val → Solution I F q h t →
        e s = classOf I (valuesEquiv I q hq hd t) := by
  refine ⟨delta hd hq hn hi,fun s h t he ht => liftClass_eq hd hq hn hi s he ht,?_⟩
  intro e he
  apply LinearMap.ext
  intro s
  obtain ⟨h,t,hs,ht⟩ := solution_of_section hd hn hi s
  exact (he s h t hs ht).trans (liftClass_eq hd hq hn hi s hs ht).symm

/-- Original inputs: a nonzero homogeneous polynomial of degree d,
a centre with positive-dimensional connected components, and r ≥ 2. -/
theorem from_homogeneous (f : Homogeneous n d) (hf : f ≠ 0)
    [Smooth (projection (Xeq (polynomial f)))] (hi : Inside I (polynomial f))
    (hp : ∀ x : I.subscheme, 0 < topologicalKrullDim (connectedComponent x))
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ (q : ℕ) (hq : 1 ≤ q), q+1 = r ∧
      Conclusion ((map_ne_zero_iff polynomial polynomial.injective).mpr hf)
        hi ((positive_iff I).mpr hp) hq := by
  exact ⟨r-1,by omega,by omega,lifting _ _ I hi ((positive_iff I).mpr hp) _ _⟩

end NcCubic.Paper.Lifting
