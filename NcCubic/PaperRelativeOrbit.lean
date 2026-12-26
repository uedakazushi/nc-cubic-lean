/- The GL orbit of the standard k-block sum as a subvariety of the
exterior cube. Its ideal is the kernel of the normalized frame chart.
Neither the cubic nor the smoothness open enters the orbit calculation. -/
module
public import NcCubic.PaperRelativeDimension
public import NcCubic.PaperFamilyAlgebra

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations Geometry.KoszulCoordinates

variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m)
  {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def tensorPull (M : Square N A) : Fermat.Param N →ₐ[ℂ] A :=
  (parametersEquiv N ℂ A).symm (volume e M)

theorem tensorPull_map (M : Square N A) (f : A →ₐ[ℂ] B) :
    f.comp (tensorPull e M) = tensorPull e (f.toRingHom.mapMatrix M) := by
  apply (parametersEquiv N ℂ B).injective
  rw [parameters_comp,tensorPull,tensorPull,Equiv.apply_symm_apply,Equiv.apply_symm_apply,volume_base]

theorem volume_transform (g : GLN N ℂ) :
    tensorTransform g (volume e 1) = volume e g.val := by
  rw [volume,map_sum,volume]
  apply Finset.sum_congr rfl
  intro s _
  rw [tensorTransform,exteriorPower.map_apply_ιMulti]
  congr 1
  funext a i
  simp [active,Matrix.mulVec,Matrix.one_apply,dotProduct,mul_ite]

def tensorPoint (P : Exterior N ℂ) : PrimeSpectrum (Fermat.Param N) :=
  ⟨RingHom.ker ((parametersEquiv N ℂ ℂ).symm P).toRingHom,RingHom.ker_isPrime _⟩

def orbit : Set (PrimeSpectrum (Fermat.Param N)) :=
  Set.range (fun g : GLN N ℂ => tensorPoint (tensorTransform g (volume e 1)))

abbrev OrbitRing := MvPolynomial (Slots e) ℂ
def orbitMap : Fermat.Param N →ₐ[ℂ] OrbitRing e :=
  tensorPull e (normalize e X)

def orbitIdeal : Ideal (Fermat.Param N) := RingHom.ker (orbitMap e).toRingHom

instance prime_orbit : (orbitIdeal e).IsPrime := RingHom.ker_isPrime _

theorem orbitMap_map (x : Slots e → A) :
    (aeval x).comp (orbitMap e) = tensorPull e (normalize e x) := by
  rw [orbitMap,tensorPull_map,normalize_base]
  have he : (aeval x).toRingHom ∘ (X : Slots e → OrbitRing e) = x := by
    funext i
    exact aeval_X x i
  rw [he]

theorem orbit_to_kernel {p : Fermat.Param N} (h : p ∈ PrimeSpectrum.vanishingIdeal (orbit e)) :
    p ∈ orbitIdeal e := by
  let D := (normalize e (X : Slots e → OrbitRing e)).det
  have hd (x : Slots e → ℂ) : eval x D = (normalize e x).det := by
    rw [show D = _ from rfl,RingHom.map_det,normalize_base]
    exact congrArg (fun z => (normalize e z).det) (funext fun i => eval_X i)
  have hn : D ≠ 0 := by
    intro he
    have ha := hd 0
    rw [he,map_zero,normalize_zero,Matrix.det_one] at ha
    exact zero_ne_one ha
  change orbitMap e p = 0
  apply (mul_eq_zero.mp (show D * orbitMap e p = 0 from ?_)).resolve_left hn
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_zero,hd]
  by_cases hx : (normalize e x).det = 0
  · rw [hx,zero_mul]
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hx
  have ht : tensorPoint (volume e (normalize e x)) ∈ orbit e :=
    ⟨g,congrArg tensorPoint (volume_transform e g)⟩
  have hh : tensorPull e (normalize e x) p = 0 :=
    (PrimeSpectrum.mem_vanishingIdeal _ _).mp h _ ht
  rw [← orbitMap_map] at hh
  exact mul_eq_zero_of_right _ hh

theorem kernel_to_orbit {p : Fermat.Param N} (h : p ∈ orbitIdeal e) :
    p ∈ PrimeSpectrum.vanishingIdeal (orbit e) := by
  let M := universalMatrix N k m
  have hn : certificate e M ≠ 0 := by
    intro hz
    let x : Input (All N) k m := input (fun ij => (1 : Square N ℂ) ij.1 ij.2) 0
    have hh := certificate_map e M (eval x)
    change _ = certificate e (value M x) at hh
    rw [hz,map_zero,show value M x = 1 from value_universal _ _,certificate_one] at hh
    exact zero_ne_one hh
  have hv : tensorPull e M p = 0 := by
    apply (mul_eq_zero.mp (show certificate e M * tensorPull e M p = 0 from ?_)).resolve_left hn
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero,certificate_map]
    by_cases hx : certificate e (value M x) = 0
    · exact mul_eq_zero_of_left hx _
    have ht := congrArg (aeval (R := ℂ) (coordinates e (value M x))) (show orbitMap e p = 0 from h)
    rw [← AlgHom.comp_apply,orbitMap_map,map_zero] at ht
    change (parametersEquiv N ℂ ℂ).symm (volume e (normalized e (value M x))) p = 0 at ht
    rw [normalized_volume e _ hx] at ht
    apply mul_eq_zero_of_right
    change (aeval x).comp (tensorPull e M) p = 0
    rw [tensorPull_map]
    exact ht
  rw [PrimeSpectrum.mem_vanishingIdeal]
  rintro _ ⟨g,rfl⟩
  change p ∈ (tensorPoint (tensorTransform g (volume e 1))).asIdeal
  rw [volume_transform]
  let x : Input (All N) k m := input (fun ij => g.val ij.1 ij.2) 0
  have hx := congrArg (aeval (R := ℂ) x) hv
  rw [← AlgHom.comp_apply,tensorPull_map,map_zero] at hx
  change tensorPull e (value M x) p = 0 at hx
  rw [show value M x = g.val from value_universal _ _] at hx
  exact hx

theorem ideal_orbit : PrimeSpectrum.vanishingIdeal (orbit e) = orbitIdeal e :=
  le_antisymm (fun _ h => orbit_to_kernel e h) (fun _ h => kernel_to_orbit e h)

theorem orbit_irreducible : IsIrreducible (orbit e) := by
  rw [PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime,ideal_orbit]
  infer_instance

end NcCubic.Paper.Relative
