/- From local representatives of a fixed rational projective tuple to
one representative on the entire punctured spectrum. -/
module
public import NcCubic.PolarSheafGenerator
public import NcCubic.PolarSheafHartogs

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.Divisors (puncturedSpectrum)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {A ι : Type} [CommRing A] [IsDomain A]

theorem generates_of_picard {X : Scheme.{0}} (t : A →+* Γ(X,⊤)) (ht : Function.Bijective t)
    (hPic : Subsingleton X.picardGroup) (p : ι → A) (hp : p ≠ 0) (hc : Covers t p) :
    ∃ v : ι → A, Parallel p v ∧ ∀ q, Parallel p q → ∃ a : A, a • v = q := by
  obtain ⟨w,hw⟩ := global_generator t hp hc hPic
  choose v hv using fun i => ht.surjective (w.val i)
  refine ⟨v,?_,?_⟩
  · intro i j
    apply ht.injective
    rw [map_mul,map_mul,hv i,hv j]
    have he := w.property p (fun _ _ => rfl) i j
    rw [scalar_top] at he
    exact he
  · intro q hq
    let s : tuples t p ⊤ := ⟨_,tuple_of_parallel t hp hq ⊤⟩
    obtain ⟨c,he⟩ := hw.surjective s
    obtain ⟨a,ha⟩ := ht.surjective c
    refine ⟨a,funext fun i => ht.injective ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,map_mul,ha,hv i]
    have hi : c * w.val i = scalar t ⊤ (q i) :=
      congrArg (fun z : tuples t p ⊤ => z.val i) he
    rwa [scalar_top] at hi

/-- A depth-two local domain with trivial Picard group on its punctured
spectrum admits one homogeneous-coordinate tuple with no common zero
there, as soon as this holds locally for the given projective point. -/
theorem exists_freeAway_of_picard [IsLocalRing A]
    (hd : (2 : ℕ∞) ≤ Module.depth A (maximalIdeal A) A)
    (hPic : Subsingleton (puncturedSpectrum A).toScheme.picardGroup)
    (p : ι → A) (hp : p ≠ 0)
    (hl : ∀ P : Ideal A, P.IsPrime → ¬maximalIdeal A ≤ P →
      ∃ q : ι → A, Parallel p q ∧ ∃ i, q i ∉ P) :
    ∃ v : ι → A, FreeAway (maximalIdeal A) v ∧ Parallel p v := by
  have hc : Covers (puncturedScalars A) p := by
    intro x
    let y : PrimeSpectrum A := (puncturedSpectrum A).ι x
    have hn : ¬ maximalIdeal A ≤ y.asIdeal := by
      intro h
      have he : y = closedPoint A :=
        PrimeSpectrum.ext (le_antisymm (le_maximalIdeal y.isPrime.ne_top) h)
      exact x.property he
    obtain ⟨q,hq,i,hi⟩ := hl y.asIdeal y.isPrime hn
    exact ⟨q,hq,i,(mem_basicOpen_puncturedScalars x _).mpr hi⟩
  obtain ⟨v,hv,hg⟩ := generates_of_picard (puncturedScalars A)
    (bijective_puncturedScalars hd) hPic p hp hc
  refine ⟨v,(free_iff _).mpr ?_,hv⟩
  intro P hP hn
  obtain ⟨q,hq,i,hi⟩ := hl P hP hn
  obtain ⟨a,rfl⟩ := hg q hq
  exact ⟨i,fun h => hi (P.mul_mem_left a h)⟩

end NcCubic.Paper.Polar
