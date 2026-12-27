/- The good set of directions and a dense principal open on the cubic
where the actual analytic leaves close to residual quadrics. -/
module
public import NcCubic.PaperFamilyResidualDirections

@[expose] public noncomputable section
namespace NcCubic.Paper.Residual
open MvPolynomial BlockRank Integrals Closure CubicLocus Log Fibres
variable {n m : ℕ} {F : Poly 1 (m+1)} {f : Potentials 1 (m+1)}

/-- A nonzero cubic in the centre variables alone cannot vanish identically
on our cubic. Degree forces a constant quotient, ruled out by an active
partial derivative. -/
theorem distinct (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) {D : MvPolynomial (Fin (m+1)) ℂ}
    (hd : D.IsHomogeneous 3) (hne : D ≠ 0) :
    ¬ F ∣ rename Sum.inr D := by
  let G : Poly 1 (m+1) := rename Sum.inr D
  have hG : G ≠ 0 := fun h => hne ((rename_eq_zero_iff_of_injective D Sum.inr_injective).mp h)
  have hdeg : G.IsHomogeneous 3 := hd.rename_isHomogeneous
  have hz : pderiv (.inl (0,0)) G = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i,_,hi⟩ := mem_vars_rename Sum.inr D h
    exact Sum.inr_ne_inl hi
  rintro ⟨p,hp'⟩
  change G = F * p at hp'
  have hnp : p ≠ 0 := fun h => hG (by rw [hp',h,mul_zero])
  have ht := hdeg.totalDegree hG
  rw [hp',totalDegree_mul_of_isDomain hp.ne_zero hnp,hF.totalDegree hp.ne_zero] at ht
  have hconst := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)
  have hder : pderiv (.inl (0,0)) p = 0 := by rw [hconst,pderiv_C]
  rw [hp',pderiv_mul,hder,mul_zero,add_zero] at hz
  exact (mul_ne_zero (hn _) hnp) hz

theorem regular_directions (hN : 5 ≤ 3*1+(m+1)) (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) (hd : (matrices (normal F)).det ≠ 0) :
    Generically F fun x => RegularAt F x ∧ x (.inr 0) ≠ 0 ∧
      (polar (combination (normal F) (centerRatios x))).det ≠ 0 := by
  obtain ⟨d,p,hpdeg,⟨w,hw,hnw⟩,hreg,_⟩ :=
    (generic_pivot hN hf hsum hF hp hn (.inl 0) (fun _ h => (Sum.inl_ne_inr h).elim)).2
  have hnd : ¬ F ∣ p := by
    rintro ⟨q,hq⟩
    exact hnw (by rw [hq,map_mul,hw,zero_mul])
  have hD : (rename Sum.inr (matrices (normal F)).det : Poly 1 (m+1)).IsHomogeneous 3 :=
    (homogeneous_det _).rename_isHomogeneous
  refine generic_of_homogeneous ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    (hpdeg.mul hD) (fun h => (hp.dvd_or_dvd h).elim hnd
      (distinct hF hp hn (homogeneous_det _) hd)) ?_
  intro x hx h
  rw [map_mul,eval_rename] at h
  obtain ⟨hx',hr,h0⟩ := hreg x hx (left_ne_zero_of_mul h)
  have h0' : x (.inr 0) ≠ 0 := by simpa [Log.system] using h0
  refine ⟨hx',hr,h0',?_⟩
  have he : centerRatios x = (x (.inr 0))⁻¹ • (x ∘ Sum.inr) := by
    funext j
    simp [centerRatios,div_eq_mul_inv,mul_comm]
  rw [← eval_det,he,homogeneous_eval (homogeneous_det _)]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0')) (right_ne_zero_of_mul h)

/-- The nonzero normal discriminant, the conic system in all good
directions, and the same dense-open assertion directly on X. -/
structure General (hsum : F = ∑ s, part f s) : Prop where
  homogeneous : ∀ a, (normal F a).IsHomogeneous 2
  basepoint : ∀ x, (∀ a, eval x (normal F a) = 0) → x = 0
  discriminant : (matrices (normal F)).det ≠ 0
  every : ∀ c, c ≠ 0 → eval c (matrices (normal F)).det ≠ 0 → ∃ Q, Fibre hsum c Q
  directions : Generically 0 fun c => ∃ Q, Fibre hsum c Q
  cubic : Generically F fun x => RegularAt F x ∧ x (.inr 0) ≠ 0 ∧
    ∃ Q S, x ∈ coneOver S ∧ CubicLeaf hsum S ∧ Surface F (centerRatios x) Q S

theorem general (hN : 5 ≤ 3*1+(m+1)) {hsum : F = ∑ s, part f s}
    {hf : ∀ s, (f s).IsHomogeneous 3} (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) (hiso : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0)
    (hl : Leaves n hsum hf) (h0 : PlaneGradient.restrict (f 0) = 0) :
    General hsum := by
  have hbase := basepoint_free hsum hf h0 hiso
  have hd := discriminant _ (normal_degree hF) hbase
  refine ⟨normal_degree hF,hbase,hd,?_,
    (general_conic _ (normal_degree hF) hbase).mono ?_,
    (regular_directions hN hsum hf hF hp hn hd).mono ?_⟩
  · intro c hc h
    rw [eval_det] at h
    exact direction hF hl h0 hc h
  · exact fun _ _ hc h => direction hF hl h0 hc h.1
  · rintro x hz hx ⟨hr,hx0,he⟩
    obtain ⟨S,hxS,hs⟩ := through hF hl hx hz hr
    obtain ⟨Q,e⟩ := equation hsum hF h0 he
    exact ⟨hr,hx0,Q,S,hxS,hs,surface hf hF hs hxS hx0 e⟩

end NcCubic.Paper.Residual
