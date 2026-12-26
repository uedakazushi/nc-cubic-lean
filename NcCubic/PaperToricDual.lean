/- Functorial dual numbers over arbitrary complex test algebras. -/
module
public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public noncomputable section
namespace NcCubic.Paper.Infinitesimal
open TrivSqZeroExt
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def pair {A : Type} (x y : A) : DualNumber A := (x,y)
@[simp] theorem fst_pair {A : Type} (x y : A) : (pair x y).fst = x := rfl
@[simp] theorem snd_pair {A : Type} (x y : A) : (pair x y).snd = y := rfl

def reduce (R : Type) [CommRing R] [Algebra ℂ R] : DualNumber R →ₐ[ℂ] R :=
  fstHom ℂ R R

def extend (R : Type) [CommRing R] [Algebra ℂ R] : R →ₐ[ℂ] DualNumber R :=
  inlAlgHom ℂ R R

def dualMap (e : R →ₐ[ℂ] S) : DualNumber R →ₐ[ℂ] DualNumber S where
  toFun x := pair (e x.fst) (e x.snd)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem dualMap_comp (e : R →ₐ[ℂ] S) :
    (dualMap e).comp (extend R) = (extend S).comp e := by
  apply AlgHom.ext
  intro x
  exact TrivSqZeroExt.ext rfl (map_zero e)

theorem reduce_extend : (reduce R).comp (extend R) = AlgHom.id ℂ R := by
  apply AlgHom.ext
  intro x
  rfl

theorem spec_reduce_surjective : Function.Surjective (PrimeSpectrum.comap (reduce R).toRingHom) := by
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _
    (show Function.Surjective (reduce R).toRingHom from fun x => ⟨inl x,rfl⟩)]
  apply Set.eq_univ_of_forall
  intro p a ha
  have h : a.fst = 0 := ha
  exact p.isPrime.mem_of_pow_mem 2 (by
    have hz : a ^ 2 = 0 := by ext <;> simp [pow_two,h]
    rw [hz]
    exact p.asIdeal.zero_mem)

end NcCubic.Paper.Infinitesimal
