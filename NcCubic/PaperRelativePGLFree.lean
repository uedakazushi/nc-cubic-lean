/- Coordinates on a projective-linear group chart. Normalize
one matrix entry to one and retain all the others. A unit in the
mixed matrix allows recovery of the normalized matrix. -/
module
public import NcCubic.PaperRelativePGLFunctor
public import NcCubic.PaperRelativeGroupChartData

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family
open RelativeGroup (Entry entry denominator encode encode_open encode_matrix decode_exists)
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

abbrev Other (i : Entry N) := {k : Entry N // k ≠ i}

def fill (i : Entry N) (v : Other i → A) : Entry N → A := fun k =>
  if h : k = i then 1 else v ⟨k,h⟩

def condition (i j : Entry N) (v : Other i → A) := denominator i j (fill i v)

theorem condition_map (i j : Entry N) (v : Other i → A) (f : A →+* B) :
    f (condition i j v) = condition i j (f ∘ v) := by
  rw [condition,RelativeGroup.denominator_map,condition]
  congr 1
  funext k
  simp only [Function.comp_apply,fill]
  split <;> simp

theorem normalized_unique {g h : Change N A} (i j : Entry N)
    (hg : entry g true i = 1) (hh : entry h true i = 1)
    (hu : IsUnit (mixed (raw g) i j)) (he : raw g = raw h) : g.1 = h.1 := by
  have e (k : Entry N) := congrArg (fun r => mixed r k j) he
  have hv : entry g false j = entry h false j := by
    simpa only [mixed_raw,hg,hh,one_mul] using e i
  rw [mixed_raw,hg,one_mul] at hu
  apply Units.ext
  ext a b
  have h' := e (a,b)
  simp only [mixed_raw,← hv] at h'
  exact hu.mul_left_inj.mp h'

abbrev MixedPoints (i j : Entry N) (A : Type) [CommRing A] [Algebra ℂ A] :=
  {x : Point N A // IsUnit (mixed x.val i j)}
abbrev FreePoints (i j : Entry N) (A : Type) [CommRing A] :=
  {v : Other i → A // IsUnit (condition i j v)}

variable {i j : Entry N} [Algebra ℂ A] [Algebra ℂ B]

def normalized (x : MixedPoints i j A) : Change N A := (x.val.property.lift x.property).choose

theorem raw_normalized (x : MixedPoints i j A) :
    raw (normalized x) = x.val.val := (x.val.property.lift x.property).choose_spec.1

theorem entry_normalized (x : MixedPoints i j A) :
    entry (normalized x) true i = 1 := (x.val.property.lift x.property).choose_spec.2.1

theorem unit_normalized (x : MixedPoints i j A) :
    IsUnit (mixed (raw (normalized x)) i j) := by rw [raw_normalized]; exact x.property

theorem fill_normalized (x : MixedPoints i j A) :
    fill i (fun k => entry (normalized x) true k.val) = encode i (normalized x) := by
  have h : (normalized x).2 = 1 := (x.val.property.lift x.property).choose_spec.2.2
  funext k
  by_cases hk : k = i <;> simp [fill,encode,hk,h]

def select (x : MixedPoints i j A) : FreePoints i j A :=
  ⟨fun k => entry (normalized x) true k.val,by
    rw [condition,fill_normalized]
    exact (encode_open i j _ (entry_normalized x)).mpr (unit_normalized x)⟩

theorem select_bijective (i j : Entry N) (A : Type) [CommRing A] [Algebra ℂ A] :
    Function.Bijective (select (i := i) (j := j) (A := A)) := by
  constructor
  · intro x y he
    have h : encode i (normalized x) = encode i (normalized y) := by
      rw [← fill_normalized,← fill_normalized]
      exact congrArg (fun z => fill i z.val) he
    have hg : (normalized x).1 = (normalized y).1 := by
      apply Units.ext
      rw [← encode_matrix _ _ (entry_normalized x),← encode_matrix _ _ (entry_normalized y),h]
    exact Subtype.ext (Subtype.ext (by rw [← raw_normalized x,← raw_normalized y,raw_fst hg]))
  · intro v
    obtain ⟨g,hg,he,hu⟩ := decode_exists i j (fill i v.val) v.property
    let x : MixedPoints i j A := ⟨Point.change g,hu⟩
    have hn : (normalized x).1 = g.1 :=
      normalized_unique i j (entry_normalized x) hg (unit_normalized x) (raw_normalized x)
    refine ⟨x,Subtype.ext ?_⟩
    funext k
    change (normalized x).1.val k.val.1 k.val.2 = _
    rw [hn]
    simpa [encode,fill,k.property,entry,RelativeGroup.direct] using congrFun he k.val

theorem select_natural (x : MixedPoints i j A) (y : MixedPoints i j B)
    (f : A →ₐ[ℂ] B) (h : y.val.val = f ∘ x.val.val) :
    (select y).val = f ∘ (select x).val := by
  have hn : (normalized y).1 = (Change.base f.toRingHom (normalized x)).1 := by
    apply normalized_unique i j (entry_normalized y) _ (unit_normalized y)
    · rw [raw_normalized,raw_base,raw_normalized]
      exact h
    · exact (congrArg f (entry_normalized x)).trans (map_one _)
  funext k
  change (normalized y).1.val k.val.1 k.val.2 = _
  rw [hn]
  rfl

end NcCubic.Paper.RelativePGL
