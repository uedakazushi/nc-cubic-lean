/- A regular pair on a hypersurface from two successive choices
of linear projections. -/
module
public import NcCubic.PolarFactorLine

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Family
variable {N : ℕ} {x y : Vec N} {f p q a : S N}

theorem Along.cancel (hp : Along x p) (hf : eval x f ≠ 0) (h : p ∣ f*a) : p ∣ a := by
  apply (zero_iff p a).mp
  apply line_regular (red p) hf
  obtain ⟨t,ht⟩ := h
  rw [ht,map_mul,hp.vanish _ (red_self p),zero_mul]

theorem Along.ne (hp : Along x p) (hf : eval x f ≠ 0) (hf₀ : eval 0 f = 0) (hn : p ≠ 0) :
    red f p ≠ 0 := by
  intro hz
  obtain ⟨a,ha⟩ := (zero_iff f p).mp hz
  obtain ⟨b,hb⟩ := hp.cancel hf (show p ∣ f*a from ha ▸ dvd_refl _)
  have he : 1 = f*b := by
    apply mul_left_cancel₀ hn
    calc
      p * 1 = f * a := by rwa [mul_one]
      _ = p * (f*b) := by rw [hb]; ring
  have hu := congrArg (eval (0 : Vec N)) he
  rw [map_one,map_mul,hf₀,zero_mul] at hu
  exact one_ne_zero hu

theorem Along.cancel_two (hp : Along x p) (hq : Along x q) (hf : eval x f ≠ 0)
    (h : f*a ∈ rel p ⊔ rel q) : a ∈ rel p ⊔ rel q := by
  let r := Ideal.Quotient.mk (rel p ⊔ rel q)
  have hz : r p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le_sup_left (a := rel p) (Ideal.subset_span (by simp)))
  have hw : r q = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le_sup_right (b := rel q) (Ideal.subset_span (by simp)))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply line_regular r hf
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [← he,map_add,map_mul,map_mul,hp.vanish _ hz,hq.vanish _ hw,zero_mul,zero_mul,add_zero]

theorem Along.regular (hp : Along x p) (hq : Along x q) (hy : Along y q)
    (hf : eval x f ≠ 0) (hf₀ : eval 0 f = 0) (hpy : eval y p ≠ 0) (hn : q ≠ 0) :
    RegularPair (red f p) (red f q) := by
  refine ⟨hp.ne hf hf₀ (fun h => hpy (by rw [h,map_zero])),hq.ne hf hf₀ hn,?_⟩
  intro a b he
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hd : f ∣ q*a - p*b := by
    rw [← zero_iff,map_sub,map_mul,map_mul,sub_eq_zero]
    exact he
  obtain ⟨c,hc⟩ := hd
  have hc' : f*c ∈ rel p ⊔ rel q := by
    rw [← hc]
    exact Ideal.sub_mem _ (le_sup_right (b := rel q) (Ideal.mem_span_singleton.mpr (dvd_mul_right q a)))
      (le_sup_left (a := rel p) (Ideal.mem_span_singleton.mpr (dvd_mul_right p b)))
  obtain ⟨u,hu,v,hv,hc'⟩ := Submodule.mem_sup.mp (hp.cancel_two hq hf hc')
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨e,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have he' : p * (b + f*d) = q * (a - f*e) := by
    rw [← hc'] at hc
    linear_combination -hc
  obtain ⟨w,hw⟩ := hy.cancel hpy (show q ∣ p * (b + f*d) from ⟨_,he'⟩)
  have h : p*w = a - f*e := by
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,← hw,he']
  refine ⟨red f w,?_⟩
  rw [← map_mul,h,map_sub,map_mul,red_self,zero_mul,sub_zero]

end NcCubic.Paper.Polar.Formal
