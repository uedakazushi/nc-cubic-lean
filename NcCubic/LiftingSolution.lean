/- One solution records a representative of the obstruction on the
whole infinitesimal neighbourhood, given a global lift. -/
module
public import NcCubic.LiftingOverlap
public import NcCubic.LiftingQuotient

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Geometry.ProjectiveCoordinateDerivatives
attribute [local instance] secAlg
set_option maxHeartbeats 700000

variable {n d q : ℕ} {I : (P n).IdealSheafData} {F h g : A0 n d}
    {t u : Sec (I^q)}

def Solution (I : (P n).IdealSheafData) (F : A0 n d) (q : ℕ) (h : A0 n d)
    (t : Sec (I^q)) : Prop :=
  ∀ j, ∃ b : Γ(P n,coordinateOpen j), Rep (I^q) t b ∧ Correct I F (q+1) h j b

theorem Solution.exists_of_along (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    (ha : Along I F (q+1) (restriction F h)) : ∃ t, Solution I F q h t := by
  have := separated n
  choose c hc using (correct_iff I F _ h hn).mp ha
  let J := I^q
  let U := fun j => J.subschemeι ⁻¹ᵁ coordinateOpen j
  have hu : iSup U = ⊤ := by
    unfold U
    rw [← J.subschemeι.preimage_iSup,union_charts,J.subschemeι.preimage_top]
  let s : ∀ j, Γ(J.subscheme,U j) := fun j => J.subschemeι.app _ (c j)
  have he (j k : Fin (n+1)) :
      res (show U j ⊓ U k ≤ _ from inf_le_left) (s j) = res inf_le_right (s k) := by
    let V : (P n).affineOpens := ⟨_,(aff j).2.inf (aff k).2⟩
    let l : V.1 ≤ coordinateOpen j := inf_le_left
    let r : V.1 ≤ coordinateOpen k := inf_le_right
    refine (res_pull J.subschemeι l _).trans (Eq.trans ?_ (res_pull J.subschemeι r _).symm)
    exact (pull_eq J V _ _).mpr (compatible hn hi V j k l r (hc j) (hc k))
  obtain ⟨a,ha',_⟩ := glue U hu s he
  exact ⟨a,fun j => ⟨c j,(ha' j).symm,hc j⟩⟩

theorem Solution.unique (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    (hs : Solution I F q h t) (hs' : Solution I F q h u) : t = u := by
  apply charts_ext
  intro j
  obtain ⟨a,ha,ea⟩ := hs j
  obtain ⟨b,hb,eb⟩ := hs' j
  have he := compatible hn hi (aff j) j j le_rfl le_rfl ea eb
  rw [res_id,res_id] at he
  exact ha.symm.trans (((pull_eq (I^q) (aff j) a b).mpr he).trans hb)

theorem Solution.add (hs : Solution I F q h t) (hs' : Solution I F q g u) :
    Solution I F q (h+g) (t+u) := by
  intro j
  obtain ⟨a,ha,ea⟩ := hs j
  obtain ⟨b,hb,eb⟩ := hs' j
  refine ⟨a+b,?_,?_⟩
  · unfold Rep at *
    rw [map_add,map_add,ha,hb]
  · unfold Correct
    rw [loc_add,mul_add,add_sub_add_comm]
    exact Ideal.add_mem _ ea eb

theorem Solution.smul (hs : Solution I F q h t) (c : ℂ) : Solution I F q (c • h) (c • t) := by
  intro j
  obtain ⟨a,ha,ea⟩ := hs j
  let b := atOpen (coordinateOpen j) (scalar (base n) c)
  refine ⟨b*a,?_,?_⟩
  · unfold Rep at *
    rw [Algebra.smul_def,map_mul,map_mul,ha]
    exact congrArg (· * _) (pull_const (base n) (I^q).subschemeι (coordinateOpen j) c)
  · change loc d j (c • h) - _ ∈ _
    rw [loc_csmul,mul_left_comm (loc d j F) b a,← mul_sub]
    exact Ideal.mul_mem_left _ _ ea

theorem Solution.constant (I : (P n).IdealSheafData) (F : A0 n d) (q : ℕ) (c : ℂ) :
    Solution I F q (c • F) (scalar (projection (I^q)) c) := by
  intro j
  refine ⟨atOpen (coordinateOpen j) (scalar (base n) c),?_,?_⟩
  · exact pull_const (base n) (I^q).subschemeι (coordinateOpen j) c
  · unfold Correct
    rw [loc_csmul,mul_comm,sub_self]
    exact Ideal.zero_mem _

end NcCubic.Paper.Lifting
