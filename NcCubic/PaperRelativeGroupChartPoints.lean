/- The mixed principal chart is represented by independent entries
with one determinant condition. -/
module
public import NcCubic.PaperRelativeGroupChartData

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev MixedPoints (i j : Entry N) (A : Type) [CommRing A] [Algebra ℂ A] :=
  {x : Point N A // IsUnit (mixed x.val i j)}
abbrev FreePoints (i j : Entry N) (A : Type) [CommRing A] :=
  {v : Entry N → A // IsUnit (denominator i j v)}

omit [Algebra ℂ A] in
theorem normalized_unique {g h : Change N A} (i : Entry N)
    (hg : entry g true i = 1) (hh : entry h true i = 1) (he : raw g = raw h) : g = h := by
  obtain ⟨u,rfl⟩ := (raw_eq_iff (Nat.pos_of_ne_zero (fun hz => by
    have := i.1.isLt; omega)) g h).mp he
  have hu : u = 1 := by
    apply Units.ext
    rw [entry_mul] at hh
    simpa [entry_center,mul_ite,hg] using hh
  rw [hu]
  change g = g * ((scalar N) 1,(1 : Aˣ)^3)
  rw [map_one,one_pow]
  exact (mul_one _).symm

variable {i j : Entry N}
def normalized (x : MixedPoints i j A) : Change N A :=
  (x.val.property.lift x.property).choose

theorem raw_normalized (x : MixedPoints i j A) :
    raw (normalized x) = x.val.val := (x.val.property.lift x.property).choose_spec.1

theorem entry_normalized (x : MixedPoints i j A) :
    entry (normalized x) true i = 1 := (x.val.property.lift x.property).choose_spec.2

def select (x : MixedPoints i j A) : FreePoints i j A :=
  ⟨encode i (normalized x),(encode_open i j _ (entry_normalized x)).mpr (by
    rw [raw_normalized]; exact x.property)⟩

theorem select_bijective (i j : Entry N) (A : Type) [CommRing A] [Algebra ℂ A] :
    Function.Bijective (select (i := i) (j := j) (A := A)) := by
  constructor
  · intro x y he
    have he' : encode i (normalized x) = encode i (normalized y) := congrArg Subtype.val he
    have hg : normalized x = normalized y := by
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · rw [← encode_matrix _ _ (entry_normalized x),← encode_matrix _ _ (entry_normalized y),he']
      · simpa [encode] using congrFun he' i
    exact Subtype.ext (Subtype.ext (by rw [← raw_normalized x,← raw_normalized y,hg]))
  · intro v
    obtain ⟨g,hg,he,hu⟩ := decode_exists i j v.val v.property
    let x : MixedPoints i j A := ⟨Point.change g,hu⟩
    have hn : normalized x = g :=
      normalized_unique i (entry_normalized x) hg (raw_normalized x)
    refine ⟨x,Subtype.ext ?_⟩
    change encode i (normalized x) = _
    rw [hn,he]

theorem select_natural (x : MixedPoints i j A) (y : MixedPoints i j B)
    (f : A →ₐ[ℂ] B) (h : y.val.val = f ∘ x.val.val) :
    (select y).val = f ∘ (select x).val := by
  have hn : normalized y = Change.base f.toRingHom (normalized x) := by
    apply normalized_unique i (entry_normalized y)
    · exact (congrArg f (entry_normalized x)).trans (map_one _)
    · rw [raw_normalized,raw_base,raw_normalized]
      exact h
  change encode i (normalized y) = f ∘ encode i (normalized x)
  rw [hn]
  funext k
  simp only [encode,Function.comp_apply,apply_ite f]
  split <;> rfl

end NcCubic.Paper.RelativeGroup
