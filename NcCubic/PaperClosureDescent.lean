/- Lifting primality from the hyperplane at infinity. The same argument
works with a distinguished cubic, which is used in the centre-free case. -/
module
public import NcCubic.PaperClosureProduct
public import NcCubic.Geometry.HomogeneousDivision
public import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Closure
open MvPolynomial Geometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} {d n : ℕ} {r : RingOf σ} {I : Ideal (RingOf σ)}

section
variable {R : Type} [CommRing R] {J : Ideal R} {u v x : R}

theorem mod_mem (h : x ∈ J ⊔ Ideal.span {u}) : ∃ b, x - u*b ∈ J := by
  obtain ⟨a,ha,y,hy,hx⟩ := Submodule.mem_sup.mp h
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
  exact ⟨b,by rw [← hx,add_sub_cancel_right]; exact ha⟩

theorem mem_of_mod {b : R} (h : x - u*b ∈ J) : x ∈ J ⊔ Ideal.span {u} :=
  Submodule.mem_sup.mpr ⟨_,h,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    sub_add_cancel _ _⟩

/-- A nonzero divisor u modulo J remains one after adjoining v when v
is a nonzero divisor on the section u = 0. -/
theorem cancel_after {J : Ideal R} (hJ : J.IsPrime) (hu : u ∉ J)
    (hp : (J ⊔ Ideal.span {u}).IsPrime) (hv : v ∉ J ⊔ Ideal.span {u})
    (h : u*x ∈ J ⊔ Ideal.span {v}) : x ∈ J ⊔ Ideal.span {v} := by
  obtain ⟨b,hb⟩ := mod_mem h
  have hm : v*b ∈ J ⊔ Ideal.span {u} := mem_of_mod
    (show v*b - u*x ∈ J by rw [← neg_sub]; exact J.neg_mem hb)
  obtain ⟨c,hc⟩ := mod_mem ((hp.mem_or_mem hm).resolve_left hv)
  apply mem_of_mod (b := c)
  refine (hJ.mem_or_mem (x := u) ?_).resolve_left hu
  rw [show u*(x-v*c) = (u*x-v*b)+v*(b-u*c) by ring]
  exact J.add_mem hb (J.mul_mem_left _ hc)

end

theorem component_below (hr : r.IsHomogeneous d) (hn : n < d) (b : RingOf σ) :
    homogeneousComponent n (r*b) = 0 := by
  rw [← sum_homogeneousComponent b,Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (mem_homogeneousSubmodule _ _).mp (homogeneousComponent_mem i b)
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hr.mul hi)),
    ite_eq_right (by omega)]

theorem reduce_degree (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ))
    (hr : r.IsHomogeneous d) (hd : 0 < d) {x : RingOf σ} (hx : x.IsHomogeneous n)
    (hxI : x ∉ I) (h : x ∈ I ⊔ Ideal.span {r}) :
    ∃ m < n, ∃ b : RingOf σ, b.IsHomogeneous m ∧ b ∉ I ∧ x - r*b ∈ I := by
  obtain ⟨b,hb⟩ := mod_mem h
  have hm := (mem_iff_homogeneousComponent_mem hI _).mp hb n
  rw [map_sub,homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hx),
    ite_eq_left rfl] at hm
  by_cases hn : n < d
  · rw [component_below hr hn,sub_zero] at hm
    exact (hxI hm).elim
  have he : homogeneousComponent n (r*b) = r * homogeneousComponent (n-d) b := by
    rw [← homogeneousComponent_mul_homogeneous_left _ hr,Nat.add_sub_of_le (by omega)]
  rw [he] at hm
  refine ⟨n-d,by omega,_,(mem_homogeneousSubmodule _ _).mp (homogeneousComponent_mem _ b),?_,hm⟩
  intro h'
  exact hxI (by simpa only [sub_add_cancel] using I.add_mem hm (I.mul_mem_left r h'))

theorem prime_from_section (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ))
    (hr : r.IsHomogeneous d) (hd : 0 < d)
    (hp : (I ⊔ Ideal.span {r}).IsPrime) (hc : ∀ x, r*x ∈ I → x ∈ I) : I.IsPrime := by
  have hne : I ≠ ⊤ := fun h => hp.ne_top (by rw [h,top_sup_eq])
  refine hI.isPrime_of_homogeneous_mem_or_mem hne ?_
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩ hxy
  have hx := (mem_homogeneousSubmodule _ _).mp ha
  have hy := (mem_homogeneousSubmodule _ _).mp hb
  clear ha hb
  by_contra! hn
  suffices ∀ (m a b : ℕ) (x y : RingOf σ), a + b ≤ m →
      x.IsHomogeneous a → y.IsHomogeneous b → x ∉ I → y ∉ I → x*y ∈ I → False from
    this _ a b x y le_rfl hx hy hn.1 hn.2 hxy
  clear x y a b hxy hn hx hy
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b x y hab hx hy hnx hny hxy
    have step (a b : ℕ) (x y : RingOf σ) (hab : a+b ≤ m)
        (hx : x.IsHomogeneous a) (hy : y.IsHomogeneous b) (hnx : x ∉ I) (hny : y ∉ I)
        (hxy : x*y ∈ I) (hmod : x ∈ I ⊔ Ideal.span {r}) : False := by
      obtain ⟨c,hc',z,hz,hnz,hxz⟩ := reduce_degree hI hr hd hx hnx hmod
      apply ih (c+b) (by omega) c b z y le_rfl hz hy hnz hny
      apply hc
      rw [show r*(z*y) = x*y - (x-r*z)*y by ring]
      exact I.sub_mem hxy (I.mul_mem_right _ hxz)
    have hxy' : x*y ∈ I ⊔ Ideal.span {r} := Submodule.mem_sup_left hxy
    rcases hp.mem_or_mem hxy' with h|h
    · exact step a b x y hab hx hy hnx hny hxy h
    · exact step b a y x (by omega) hy hx hny hnx (mul_comm x y ▸ hxy) h

end NcCubic.Paper.Closure
