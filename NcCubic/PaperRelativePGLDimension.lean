/- The projective-linear group is integral, and its Krull dimension
equals the number of free coordinates in a normalized chart. -/
module
public import NcCubic.PaperRelativePGLStandard
public import NcCubic.PaperRelativeGroupDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open RelativeGroup (Entry entry direct generic generic_value GLring dimension_away)
open MvPolynomial
variable {N : ℕ}
theorem relations_generic (N : ℕ) :
    relations N = RingHom.ker (aeval (raw (generic N)) : Poly N →ₐ[ℂ] GLring N).toRingHom := by
  ext p
  constructor
  · intro hp
    exact hp _ _
  · intro hp A _ _ g
    obtain ⟨f,rfl⟩ := generic_value g
    change aeval (raw (generic N)) p = 0 at hp
    rw [raw_base]
    change aeval (fun i => f (raw (generic N) i)) p = 0
    rw [← comp_aeval_apply,hp,map_zero]

instance relations_prime (N : ℕ) : (relations N).IsPrime := by
  rw [relations_generic]
  exact RingHom.ker_isPrime _

theorem domain (N : ℕ) : IsDomain (RingOf N) := by infer_instance

theorem slot_ne (a : Fin N) : slot (a,a) (a,a) ≠ 0 := by
  let f := (points N ℂ).symm (Point.change 1)
  have he : f (slot (a,a) (a,a)) = mixed (raw (1 : Family.Change N ℂ)) (a,a) (a,a) :=
    congrArg (fun p : Point N ℂ => mixed p.val (a,a) (a,a)) ((points N ℂ).apply_symm_apply (Point.change 1))
  intro hz
  rw [hz,map_zero,mixed_raw] at he
  simp [entry,direct] at he

theorem delta_ne (a : Fin N) : delta (a,a) (a,a) ≠ 0 := by
  let i : Entry N := (a,a)
  let g : Family.Change N ℂ := 1
  let x : MixedPoints i i ℂ := ⟨Point.change g,by
    change IsUnit (mixed (raw g) i i)
    simp [mixed_raw,i,g,entry,direct]⟩
  let v := select x
  let f := aeval (R := ℂ) v.val
  have hu : IsUnit (f (delta i i)) := by
    change IsUnit (f.toRingHom (condition i i X))
    rw [condition_map]
    have he : f.toRingHom ∘ X = v.val := funext (aeval_X _)
    rw [he]
    exact v.property
  intro hz
  exact hu.ne_zero ((congrArg f hz).trans (map_zero _))

theorem dimension (hN : 0 < N) : ringKrullDim (RingOf N) = (N^2 - 1 : ℕ) := by
  have : Algebra.FiniteType ℂ (RingOf N) := finiteType N
  let a : Fin N := ⟨0,hN⟩
  rw [dimension_away (slot_ne a),ringKrullDim_eq_of_ringEquiv (chart (a,a) (a,a)).toRingEquiv,
    ← dimension_away (delta_ne a),MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field,zero_add,ENat.card_eq_coe_fintype_card]
  rw [show Fintype.card (Other (a,a)) = N^2 - 1 from by
    simp [Other,Entry,Fintype.card_subtype_compl,pow_two]]
  rfl

end NcCubic.Paper.RelativePGL
