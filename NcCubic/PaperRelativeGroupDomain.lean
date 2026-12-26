/- The central quotient is integral, as witnessed by the generic
matrix and generic scalar. -/
module
public import NcCubic.PaperRelativeGroupGeneric

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open MvPolynomial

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

end NcCubic.Paper.RelativeGroup
