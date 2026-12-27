/- A residual quadric is the actual projective closure of each leaf
through the specified open, including each analytic component separately.
The homogeneous vanishing ideal is computed before projectivization. -/
module
public import NcCubic.PaperFamilyResidualSection
public import NcCubic.JoinContainment

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Integrals Closure Join CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {m : ℕ} {F : Poly 1 (m+1)} {f : Potentials 1 (m+1)}
  {c : Fin (m+1) → ℂ} {Q : Poly 1 1} {S : Set (Point 1 (m+1))}

def Equation.ideal (e : Equation F c Q) : GrIdeal (BlockIndex 1 1) :=
  Degeneracy.homogeneousSpan (fun _ : Unit => Q) (fun _ => e.degree)

theorem Equation.span (e : Equation F c Q) : e.ideal.toIdeal = Ideal.span {Q} := by
  change Ideal.span (Set.range fun _ : Unit => Q) = _
  simp

theorem Equation.ideal_prime (e : Equation F c Q) : e.ideal.toIdeal.IsPrime := by
  rw [e.span]
  exact (Ideal.span_singleton_prime e.prime.ne_zero).mpr e.prime

theorem Equation.height (e : Equation F c Q) : e.ideal.toIdeal.height = 1 := by
  rw [e.span]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero e.prime.ne_zero) e.prime.not_isUnit

theorem Equation.surface (e : Equation F c Q) :
    IsIntegral (Join.scheme e.ideal) ∧ topologicalKrullDim (Join.scheme e.ideal) = 2 := by
  have := e.ideal_prime
  have hsize : Nat.card (BlockIndex 1 1) = 2+2 := by simp [BlockIndex]
  have hd : ringKrullDim (Poly 1 1 ⧸ e.ideal.toIdeal) = ↑((2:ℕ)+1) := by
    rw [e.span]
    exact Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton ℂ _ hsize Q
      e.prime.ne_zero e.prime.not_isUnit
  have hv (a : BlockIndex 1 1) : X a - 1 ∉ e.ideal.toIdeal := by
    rw [e.span,Ideal.mem_span_singleton]
    rintro ⟨v,hv⟩
    have hz := congrArg (aeval (0 : BlockIndex 1 1 → ℂ)) hv
    rw [map_mul,origin_zero (by decide) e.degree,zero_mul] at hz
    simp at hz
  have hl : e.ideal.toIdeal.height < Nat.card (BlockIndex 1 1) := by
    rw [e.height,hsize]
    exact_mod_cast (by decide : 1 < (2:ℕ)+2)
  exact ⟨Join.integral e.ideal hl,by simpa using Join.proj_dimension e.ideal hd hv hl⟩

/-- Both the ambient homogeneous ideal and its equation in the
three-space u = ct are specified. -/
structure Surface (F : Poly 1 (m+1)) (c : Fin (m+1) → ℂ) (Q : Poly 1 1)
    (S : Set (Point 1 (m+1))) : Prop where
  equation : Equation F c Q
  injection : Function.Injective (linear 1 c)
  linearSpace : coneOver S ⊆ (linear 1 c).range
  integral : IsIntegral (Join.scheme equation.ideal)
  dimension : topologicalKrullDim (Join.scheme equation.ideal) = 2
  embedding : IsClosedImmersion (Join.inclusion equation.ideal ≫
    Closure.embedding (linear 1 c) injection)
  reducedIdeal : vanishingIdeal ℂ (linear 1 c ⁻¹' coneOver S) = Ideal.span {Q}
  ambientIdeal : vanishingIdeal ℂ (coneOver S) = Ideal.comap (pull (linear 1 c)) (Ideal.span {Q})

theorem cubic_cone {k n : ℕ} {G : Poly k n} {g : Potentials k n} {T : Set (Point k n)}
    {h : G = ∑ s, part g s} (hG : G.IsHomogeneous 3) (hs : CubicLeaf h T)
    {y : Space k n} (hy : y ∈ coneOver T) : eval y G = 0 := by
  obtain ⟨hy,hp⟩ := hy
  have he := hs.onCubic _ hp
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) y hy
  rw [← ha] at he
  change eval ((a : ℂ) • y) G = 0 at he
  rw [Log.homogeneous_eval hG] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ a.ne_zero)

/-- An actual central direction, with each choice of scale allowed. -/
def Direction (c : Fin (m+1) → ℂ) (x : Space 1 (m+1)) : Prop :=
  ∃ t : ℂ, t ≠ 0 ∧ ∀ j, x (.inr j) = c j * t

theorem injection (hc : c ≠ 0) : Function.Injective (linear 1 c) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  intro x y he
  funext i
  rcases i with si | t
  · exact congrFun he (.inl si)
  · obtain rfl := Fin.eq_zero t
    exact mul_left_cancel₀ hj (congrFun he (.inr j))

theorem surface_at {hsum : F = ∑ s, part f s} (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hs : CubicLeaf hsum S) {x : Space 1 (m+1)}
    (hx : x ∈ coneOver S) (hc : c ≠ 0) (hd : Direction c x) (e : Equation F c Q) :
    Surface F c Q S := by
  obtain ⟨t,ht,htx⟩ := hd
  have hfix := fixed_leaf hsum hf hF (by decide) hs.leaf hx
  have hL := injection hc
  have hlin : coneOver S ⊆ (linear 1 c).range := by
    intro y hy
    obtain ⟨a,_,ha,_⟩ := hfix y hy
    refine ⟨Sum.elim (fun si => y (.inl si)) (fun _ => a*t),?_⟩
    funext i
    rcases i with si | j
    · rfl
    · rw [linear_center,Sum.elim_inr,ha,htx,mul_left_comm]
  have hsub : e.ideal.toIdeal ≤ vanishingIdeal ℂ (linear 1 c ⁻¹' coneOver S) := by
    rw [e.span,Ideal.span_singleton_le_iff_mem,mem_vanishingIdeal_iff]
    intro y hy
    change linear 1 c y ∈ coneOver S at hy
    obtain ⟨a,ha,hc',_⟩ := hfix _ hy
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
    have hty := hc' j
    rw [linear_center,htx,mul_left_comm a] at hty
    have he := cubic_cone hF hs hy
    rw [← eval_pull,e.product,map_mul,eval_X,mul_left_cancel₀ hj hty] at he
    rw [aeval_eq_eval]
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero ha ht)
  have hdim : e.ideal.toIdeal.height + ↑(2*1+1 : ℕ) = (Nat.card (BlockIndex 1 1) : ℕ∞) := by
    rw [e.height]
    norm_num [BlockIndex]
  have hi := leaf_dense hs.leaf _ hL hlin e.ideal_prime hsub hdim
  rw [e.span] at hi
  exact ⟨e,hL,hlin,e.surface.1,e.surface.2,inferInstance,hi,
    (vanishing_pull _ _ hlin).trans (by rw [hi])⟩

theorem surface {hsum : F = ∑ s, part f s} (hf : ∀ s, (f s).IsHomogeneous 3)
    (hF : F.IsHomogeneous 3) (hs : CubicLeaf hsum S) {x : Space 1 (m+1)}
    (hx : x ∈ coneOver S) (h0 : x (.inr 0) ≠ 0) (e : Equation F (centerRatios x) Q) :
    Surface F (centerRatios x) Q S := by
  have hc : centerRatios x ≠ 0 :=
    fun h => one_ne_zero ((div_self h0).symm.trans (congrFun h 0))
  have hd : Direction (centerRatios x) x :=
    ⟨_,h0,fun j => (div_mul_cancel₀ _ h0).symm⟩
  exact surface_at hf hF hs hx hc hd e

end NcCubic.Paper.Residual
