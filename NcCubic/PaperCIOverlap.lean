/- The Leibniz rule on the overlap gives precisely a radial change
of the lifted matrix. -/
module
public import NcCubic.PaperCIBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open AlgebraicGeometry Geometry LowTwist LowTwist.Variety

theorem bracket_res {X : Scheme.{0}} (B : StructureSheafBiderivation X)
    {U V : X.Opens} (h : V ≤ U) (s t : Γ(X,U)) :
    res h (B.bracket U s t) = B.bracket V (res h s) (res h t) := B.restrict h s t

theorem bracket_product {X : Scheme.{0}} (B : StructureSheafBiderivation X)
    {U : X.Opens} (s u v : Γ(X,U)) :
    B.bracket U (s * u) (s * v) =
    s^2 * B.bracket U u v + (s*u) * B.bracket U s v + B.bracket U u s * (s*v) := by
  rw [B.leibniz_left,B.leibniz,B.leibniz,B.self_eq_zero]
  ring

variable {r n : ℕ} (Z : Variety r n) (B : StructureSheafBiderivation Z.scheme)

set_option maxHeartbeats 500000 in
theorem chart_change (x : Z.Point) (a b : Idx r) (ha : x.coord a ≠ 0) (hb : x.coord b ≠ 0) :
    ∃ u w : Vec r, ∀ j k, lift (chartEntries Z B) x a ha j k =
      lift (chartEntries Z B) x b hb j k + x.coord j * u k + w j * x.coord k := by
  let s : Z.Args 0 := ⟨x,fun j => j.elim0,fun j => j.elim0⟩
  obtain ⟨Q,hA,hB⟩ := compatible s a b ha hb
  let R := res (Z.left a b) (Z.ratio a b)
  let U (k : Idx r) := res (Z.right a b) (Z.ratio b k)
  let br := B.bracket (Z.overlap a b)
  have h₁ (f : Z.R a) : Q.ev (res (Z.left a b) f) = cEv x a ha f := hA.ev f
  have h₂ (f : Z.R b) : Q.ev (res (Z.right a b) f) = cEv x b hb f := hB.ev f
  have he (j : Idx r) : R * U j = res (Z.left a b) (Z.ratio a j) :=
    Z.ratio_mul a b _ _ j
  refine ⟨fun k => x.coord a * Q.ev (br R (U k)),
    fun j => x.coord a * Q.ev (br (U j) R),fun j k => ?_⟩
  rw [lift,lift,chartEntries,chartEntries,← h₁,← h₂,bracket_res,bracket_res,← he,← he,
    bracket_product,he,he,map_add,map_add,map_mul,map_mul,map_mul,map_pow,
    h₁,h₁,h₁,cEv_ratio,cEv_ratio,cEv_ratio]
  dsimp only [br,U]
  field_simp

theorem chart_compatible (hB : B.IsRelative Z.proj) :
    Adjunction.Compatible (chartEntries Z B) where
  skew _ _ _ := B.skew _ _ _
  normalized := chart_normalized Z B
  tangent x a ha i j := (tangency x _).mp (chart_tangent Z B hB x a ha j) i
  change := chart_change Z B

end NcCubic.Paper.Adjunction
