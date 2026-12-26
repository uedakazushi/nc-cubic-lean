/- Comparing lowest nonzero homogeneous components after clearing a
denominator at the vertex. Two everywhere-defined proportional sets
of coordinates have the same degree. -/
module
public import NcCubic.PolarBaseLocus
public import NcCubic.PolarClear
public import NcCubic.PaperClosureDescent

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open MvPolynomial Geometry Family LinearAction
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {F : Equation N ℂ} {d e : ℕ} {p q : Tuple N}

theorem degree_le_of_factor [IsDomain (Cone F)] (hp : ∀ i, (p i).IsHomogeneous d)
    (hq : ∀ i, (q i).IsHomogeneous e) (hn : reduce F p ≠ 0)
    {u : Local F} (he : u • germ F q = germ F p) : e ≤ d := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (vertex F).primeCompl u
  change u * loc F s.val = loc F a at hs
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective s.val
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h0 : b.coeff 0 ≠ 0 := by
    intro hz
    apply s.property
    rw [← hb]
    apply (vertex_mem F _).mpr
    simpa [← aeval_eq_eval,aeval_zero,constantCoeff] using hz
  by_contra! h
  apply hn
  funext i
  have hh : p i * b - q i * c ∈ F.coneIdeal.toIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply inj F
    rw [map_zero,map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,hb,← hs]
    have he' : u * loc F (Q F (q i)) = loc F (Q F (p i)) := congrFun he i
    rw [← he',mul_comm u (loc F (Q F (q i))),mul_assoc,sub_self]
  have hc := homogeneousComponent_mem_of_mem F.coneIdeal.isHomogeneous hh (d + 0)
  rw [map_sub,homogeneousComponent_mul_homogeneous_left b (hp i),homogeneousComponent_zero,
    add_zero,Closure.component_below (hq i) h c,sub_zero] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((F.coneIdeal.toIdeal.mul_unit_mem_iff_mem ((isUnit_iff_ne_zero.mpr h0).map C)).mp hc)

theorem degree_eq (hN : 3 ≤ N) (hd : (2 : ℕ∞) ≤ Module.depth (Local F) (m F) (Local F))
    (hp : ∀ i, (p i).IsHomogeneous d) (hq : ∀ i, (q i).IsHomogeneous e)
    (hpf : Everywhere F p) (hqf : Everywhere F q) (h : Parallel (reduce F p) (reduce F q)) :
    d = e := by
  have := domain F hN
  obtain ⟨x,hx,hf⟩ := cone_point F hN
  have h' := h.map (B := Local F) (loc F)
  obtain ⟨a,ha⟩ := factor hd (free_germ F hpf) h'
  obtain ⟨b,hb⟩ := factor hd (free_germ F hqf) h'.symm
  exact le_antisymm (degree_le_of_factor hq hp (reduce_ne F hf (hqf x hx hf)) ha)
    (degree_le_of_factor hp hq (reduce_ne F hf (hpf x hx hf)) hb)

end NcCubic.Paper.Polar
