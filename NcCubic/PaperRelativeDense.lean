/- The open of smooth cubics and good frames contains the standard
Fermat pair. It is dense in each of the two affine parameter spaces. -/
module
public import NcCubic.PaperRelativeClearing
public import NcCubic.PaperFermatEquation

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family BlockRank
variable {N k m : ℕ} {σ : Type} (e : Fin N ≃ BlockIndex k m)

theorem fermat_allowed (hk : 1 ≤ k) :
    ∃ p, substitute e (1 : Square N ℂ) (pack k m p) = Fermat.cubic N := by
  let F : Poly k m := ∑ i, X i ^ 3
  have hf : F.IsHomogeneous 3 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => (isHomogeneous_X _ _).pow 3)
  have he (i : BlockIndex k m) : pderiv i F = 3 * X i ^ 2 := by
    cases i <;> simp [F,pderiv_X,Pi.single_apply,mul_ite]
  have hh (s t : Fin k) (h : s ≠ t) (a b : Fin 3) :
      pderiv (.inl (s,a)) (pderiv (.inl (t,b)) F) = 0 := by
    rw [he]
    have hz : pderiv (Sum.inl (s,a)) (3 : Poly k m) = 0 := by
      rw [← map_ofNat (C : ℂ →+* Poly k m),pderiv_C]
    simp [hz,pderiv_X,Ne.symm h]
  obtain ⟨p,hp⟩ := (pack_range hk F).mpr
    (PolynomialBlocks.decomposition_of_mixed_derivatives hk _ hf hh)
  refine ⟨p,?_⟩
  rw [hp,substitute_one]
  simp only [F,map_sum,map_pow,rename_X,Fermat.cubic]
  exact e.symm.sum_comp (fun i => (X i : CubicPolynomial N) ^ 3)

variable (M : Square N (RingOf σ k m))

def Good (x : Input σ k m) : Prop :=
  certificate e (value M x) ≠ 0 ∧ HasIsolatedGradientZero (cubic e M x)

theorem exists_good (hk : 1 ≤ k)
    (h : ∀ p : Allowed k m, ∃ z, value M (input z p) = 1) :
    ∃ x, Good e M x := by
  obtain ⟨p,hp⟩ := fermat_allowed e hk
  obtain ⟨z,hz⟩ := h p
  exact ⟨input z p,by rw [Good,cubic,hz,weights_input,hp,certificate_one]
                      exact ⟨one_ne_zero,Fermat.isolated _⟩⟩

theorem good_chart (hk : 1 ≤ k) : ∃ x, Good e (chart e) x :=
  exists_good e _ hk (fun _ => ⟨0,by rw [value_chart]; exact normalize_zero e⟩)

theorem good_full (hk : 1 ≤ k) : ∃ x, Good e (universalMatrix N k m) x :=
  exists_good e _ hk (fun p => ⟨_,value_universal 1 p⟩)

theorem polynomial_good (hN : 0 < N) (h : ∃ x, Good e M x) :
    ∃ D : RingOf σ k m, D ≠ 0 ∧ ∀ x, eval x D ≠ 0 → Good e M x := by
  obtain ⟨x,hx,hg⟩ := h
  obtain ⟨q,hq,hs⟩ := smooth_polynomial_at hN (cubic_degree e M x) hg
  let f := aeval (R := ℂ) (coefficients (model e M))
  let D := certificate e M * f q
  have hd (z : Input σ k m) :
      eval z D = certificate e (value M z) * eval (coefficients (cubic e M z)) q := by
    rw [show D = _ from rfl,map_mul,certificate_map]
    congr 1
    change aeval z (aeval (coefficients (model e M)) q) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    funext i
    rw [aeval_eq_eval,coefficients,← coeff_map,model_eval]
    rfl
  refine ⟨D,fun h => ?_,fun z hz => ?_⟩
  · have he := hd x
    rw [h,map_zero] at he
    exact mul_ne_zero hx hq he.symm
  · rw [hd] at hz
    exact ⟨left_ne_zero_of_mul hz,hs _ (cubic_degree e M z) (right_ne_zero_of_mul hz)⟩

theorem vanishes (hN : 0 < N) (h : ∃ x, Good e M x) (p : Ambient N) :
    pull e M p = 0 ↔ ∀ x, Good e M x → p ∈ (atInput e M x).asIdeal := by
  simp_rw [atInput_mem]
  constructor
  · exact fun he x _ => by rw [he,map_zero]
  intro hv
  obtain ⟨D,hD,hg⟩ := polynomial_good e M hN h
  apply (mul_eq_zero.mp (show D * pull e M p = 0 from ?_)).resolve_left hD
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_zero]
  by_cases hx : eval x D = 0
  · exact mul_eq_zero_of_left hx _
  · exact mul_eq_zero_of_right _ (hv _ (hg _ hx))

end NcCubic.Paper.Relative
