/- Every nonsingular direction of the normal conic system is realized by
a regular fibre, including directions outside any prescribed affine chart. -/
module
public import NcCubic.PaperFamilyResidualInfinity
public import NcCubic.PaperIntegrals

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Integrals Closure CubicLocus Log Fibres
variable {n m : ℕ} {F : Poly 1 (m+1)} {f : Potentials 1 (m+1)}
  {c : Fin (m+1) → ℂ} {Q : Poly 1 1}

theorem active_pull (c : Fin (m+1) → ℂ) (F : Poly 1 (m+1)) (i : Fin 3) :
    pderiv (.inl (0,i)) (pull (linear 1 c) F) =
      pull (linear 1 c) (pderiv (.inl (0,i)) F) := by
  rw [linear_pull,pderiv_aeval,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [substitution,pderiv_X,Pi.single_apply]

theorem Equation.point (e : Equation F c Q) :
    ∃ y : Space 1 1, eval y Q = 0 ∧ y (.inr 0) ≠ 0 ∧
      ∃ i : Fin 3, eval y (pderiv (.inl (0,i)) Q) ≠ 0 := by
  have he : ∃ i : Fin 3, pderiv (.inl (0,i)) Q ≠ 0 := by
    by_contra! h
    have h1 := e.smooth_section 1 fun i => by rw [tangent_derivative,h,map_zero,map_zero]
    exact one_ne_zero h1
  obtain ⟨i,hi⟩ := he
  let t : Poly 1 1 := X (.inr 0)
  let d := pderiv (.inl (0,i)) Q
  have hnd (G : Poly 1 1) (hn : G ≠ 0) (hd : G.IsHomogeneous 1) : ¬ Q ∣ G := by
    intro h
    have hh := totalDegree_le_of_dvd_of_isDomain h hn
    rw [e.degree.totalDegree e.prime.ne_zero,hd.totalDegree hn] at hh
    omega
  have ha : ¬ Q ∣ t * d :=
    fun h => (e.prime.dvd_or_dvd h).elim
      (hnd t (X_ne_zero _) (isHomogeneous_X _ _)) (hnd d hi e.degree.pderiv)
  have hx : ∃ y, eval y Q = 0 ∧ eval y (t*d) ≠ 0 := by
    by_contra! h
    exact ha (dvd_of_vanish_on_cone ((Ideal.span_singleton_prime e.prime.ne_zero).mpr e.prime) h)
  obtain ⟨y,hQ,h⟩ := hx
  rw [map_mul,show eval y t = y (.inr 0) from eval_X _] at h
  exact ⟨y,hQ,left_ne_zero_of_mul h,i,right_ne_zero_of_mul h⟩

theorem Equation.regular (e : Equation F c Q) (hc : c ≠ 0) (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) :
    ∃ x : Space 1 (m+1), x ≠ 0 ∧ eval x F = 0 ∧ RegularAt F x ∧ Direction c x := by
  obtain ⟨y,hy,ht,i,hi⟩ := e.point
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  have hne : linear 1 c y (.inr j) ≠ 0 := mul_ne_zero hj ht
  refine ⟨linear 1 c y,fun h => hne (congrFun h (.inr j)),?_,?_,_,ht,
    fun r => linear_center c y r⟩
  · rw [← eval_pull,e.product,map_mul,hy,mul_zero]
  · apply (regular_iff hsum hf _).mpr
    constructor
    · intro s hs
      obtain rfl := Fin.eq_zero s
      have he := congrFun hs i
      change eval (linear 1 c y) (pderiv (.inl (0,i)) F) = 0 at he
      rw [← eval_pull,← active_pull,e.product,pderiv_mul,pderiv_X_of_ne (by simp)] at he
      simp only [zero_add,zero_mul,map_mul,eval_X] at he
      exact mul_ne_zero ht hi he
    · intro hz
      apply hne
      simpa [values,Log.system] using congrFun hz (.inl j)

theorem through {hsum : F = ∑ s, part f s} {hf : ∀ s, (f s).IsHomogeneous 3}
    (hF : F.IsHomogeneous 3) (hl : Leaves n hsum hf) {x : Space 1 (m+1)}
    (hx : x ≠ 0) (hz : eval x F = 0) (hr : RegularAt F x) :
    ∃ S, x ∈ coneOver S ∧ CubicLeaf hsum S := by
  obtain ⟨b,hb⟩ := (embedBase_range _ ((regular_iff hsum hf x).mp hr).2).mpr
    ((sumActive_values hsum x).trans hz)
  have hm : Projectivization.mk ℂ x hx ∈ cubicFibre F f hf b := by
    rw [hl.fibreEquality,hb]
    exact ⟨partialPoint_of_ne _,(rankAt_mk hF x hx).trans (regular_ranks hx hr).2⟩
  exact ⟨_,⟨hx,mem_connectedComponentIn hm⟩,hl.cubic _ _ hm⟩

/-- No smoothness of the original plane cubic is assumed. -/
structure Fibre (hsum : F = ∑ s, part f s) (c : Fin (m+1) → ℂ) (Q : Poly 1 1) : Prop where
  equation : Equation F c Q
  conic : SmoothConic (combination (normal F) c)
  exists_leaf : ∃ S x, x ∈ coneOver S ∧ Direction c x ∧ CubicLeaf hsum S
  closure : ∀ S, CubicLeaf hsum S → ∀ x ∈ coneOver S, Direction c x → Surface F c Q S

theorem direction {hsum : F = ∑ s, part f s} {hf : ∀ s, (f s).IsHomogeneous 3}
    (hF : F.IsHomogeneous 3) (hl : Leaves n hsum hf) (h0 : PlaneGradient.restrict (f 0) = 0)
    (hc : c ≠ 0) (hd : (polar (combination (normal F) c)).det ≠ 0) :
    ∃ Q, Fibre hsum c Q := by
  obtain ⟨Q,e⟩ := equation hsum hF h0 hd
  obtain ⟨x,hx,hz,hr,hc'⟩ := e.regular hc hsum hf
  obtain ⟨S,hs,hL⟩ := through hF hl hx hz hr
  exact ⟨Q,e,conic (degree (normal_degree hF) c) hd,⟨S,x,hs,hc',hL⟩,
    fun _ hT _ hy hcy => surface_at hf hF hT hy hc hcy e⟩

end NcCubic.Paper.Residual
