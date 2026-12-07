import Submission.Lib.KirbyBands
import Submission.Lib.KnotTrace

/-! Handle charts for a dotted unknot and two zero-framed attaching knots. -/

namespace Submission.Lib.MarkedHandles

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands
open Submission.Lib.KnotTrace hiding Plane

abbrev Plane := KnotTrace.Plane

/-- Real image of a rational polygon, with the endpoint convention of `PLKnot.image`. -/
noncomputable def loopImage (p : Loop) : Set R3 :=
  plCurve (p.map realPoint) '' Ico (0 : ℝ) p.length

theorem loopImage_eq {p : Loop} {P : PLKnot} (hv : p.map realPoint = P.vertices) :
    loopImage p = P.image := by
  change plCurve (p.map realPoint) '' Ico (0 : ℝ) p.length =
    plCurve P.vertices '' Ico (0 : ℝ) P.vertices.length
  rw [← hv, List.length_map]

noncomputable def floorPoint (p : Plane) : R3 := BraidClosure.mkR3 p.1 p.2 0

/-- The boundary of the disk specifying the dotted one-handle. -/
noncomputable def redCircle : Set R3 := floorPoint '' circle1

/-- Complement of the standard boundary-parallel disk in the open zero-handle.
The vertical part extends below all the attaching collars, which have depths less than one.
At height minus two it closes with a flat disk. -/
noncomputable def carved : Set FourSpace :=
  zeroHandle \ ((redCircle ×ˢ Ici (-2)) ∪ ((floorPoint '' disk2) ×ˢ {(-2 : ℝ)}))

/-- The closed attaching tube in the floor, with room beyond the normal radius used by the chart. -/
noncomputable def tubeImage (tube : Plane × Plane → R3) : Set R3 :=
  tube '' (circle1 ×ˢ {v | radius v ≤ 3 / 2})

/-- Blue and green are indexed by `false` and `true`, respectively. -/
def colored (d : Diagram) : Bool → Loop
  | false => d.blue
  | true => d.green

/-- A presentation of the interior with three open charts. The two handle charts are disjoint,
and their respective overlaps with the carved zero-handle are given by the prescribed collars. -/
def HandleAtlas (J : Bool → Knot) (T : Set TraceSpace) : Prop :=
  ∃ (tube : Bool → Plane × Plane → R3) (b : FourSpace → TraceSpace)
      (h : Bool → Plane × Plane → TraceSpace),
    (∀ i, IsZeroFraming (J i) (tube i)) ∧
    Disjoint (tubeImage (tube false)) (tubeImage (tube true)) ∧
    (∀ i, Disjoint (tubeImage (tube i)) redCircle) ∧
    IsChartOn carved b ∧ (∀ i, IsChartOn twoHandle (h i)) ∧
    T = b '' carved ∪ (h false '' twoHandle ∪ h true '' twoHandle) ∧
    IsOpen (Subtype.val ⁻¹' (b '' carved) : Set T) ∧
    (∀ i, IsOpen (Subtype.val ⁻¹' (h i '' twoHandle) : Set T)) ∧
    Disjoint (h false '' twoHandle) (h true '' twoHandle) ∧
    ∀ i, MapsTo (attach (tube i)) overlap carved ∧
      ∀ a ∈ carved, ∀ p ∈ twoHandle, b a = h i p ↔ p ∈ overlap ∧ a = attach (tube i) p

/-- One ambient isotopy relates all three components of the smooth chart presentation to
the corresponding polygons of the marked diagram. -/
def Presents (d : Diagram) (T : Set TraceSpace) : Prop :=
  ∃ (J : Bool → Knot) (Φ : TopAmbientIsotopy),
    Φ.H 1 '' redCircle = loopImage d.red ∧
    (∀ i, Φ.H 1 '' range (J i).curve = loopImage (colored d i)) ∧ HandleAtlas J T

theorem handleAtlas_swap {J : Bool → Knot} {T : Set TraceSpace} (u : HandleAtlas J T) :
    HandleAtlas (fun i => J (!i)) T := by
  obtain ⟨tube, b, h, fr, dt, dr, bc, hc, cover, bo, ho, dh, overlap_data⟩ := u
  exact ⟨fun i => tube (!i), b, fun i => h (!i), fun i => fr (!i), dt.symm,
    fun i => dr (!i), bc, fun i => hc (!i), cover.trans (by rw [union_comm (h false '' _)]; rfl),
    bo, fun i => ho (!i), dh.symm, fun i => overlap_data (!i)⟩

theorem presents_swap {r b g : Loop} {T : Set TraceSpace} :
    Presents ⟨r,b,g⟩ T ↔ Presents ⟨r,g,b⟩ T := by
  suffices h : ∀ {x y : Loop}, Presents ⟨r,x,y⟩ T → Presents ⟨r,y,x⟩ T from ⟨h,h⟩
  rintro x y ⟨J, Φ, hred, hJ, hA⟩
  exact ⟨fun i => J (!i), Φ, hred, fun i => by cases i <;> apply hJ, handleAtlas_swap hA⟩

/-- Pointwise composition of ambient isotopies. -/
def compIsotopy (Ψ Φ : TopAmbientIsotopy) : TopAmbientIsotopy where
  H t x := Ψ.H t (Φ.H t x)
  Hinv t x := Φ.Hinv t (Ψ.Hinv t x)
  continuous := Ψ.continuous.comp (continuous_fst.prodMk Φ.continuous)
  continuous_inv := Φ.continuous_inv.comp (continuous_fst.prodMk Ψ.continuous_inv)
  inv_left t x := by rw [Ψ.inv_left, Φ.inv_left]
  inv_right t x := by rw [Φ.inv_right, Ψ.inv_right]
  start := by funext x; simp [Φ.start, Ψ.start]

def invIsotopy (Φ : TopAmbientIsotopy) : TopAmbientIsotopy where
  H := Φ.Hinv
  Hinv := Φ.H
  continuous := Φ.continuous_inv
  continuous_inv := Φ.continuous
  inv_left := Φ.inv_right
  inv_right := Φ.inv_left
  start := funext fun x => by simpa [Φ.start] using Φ.inv_left 0 x

theorem invIsotopy_image (Φ : TopAmbientIsotopy) {A B : Set R3} (h : Φ.H 1 '' A = B) :
    (invIsotopy Φ).H 1 '' B = A := by
  change Φ.Hinv 1 '' B = A
  rw [← h, image_image]
  simp only [Φ.inv_left, image_id']

/-- Changing the marking by a simultaneous ambient isotopy preserves the same charts on T. -/
theorem presents_of_isotopy {d d' : Diagram} {T : Set TraceSpace} (Φ : TopAmbientIsotopy)
    (hr : Φ.H 1 '' loopImage d.red = loopImage d'.red)
    (hc : ∀ i, Φ.H 1 '' loopImage (colored d i) = loopImage (colored d' i)) :
    Presents d T → Presents d' T := by
  rintro ⟨J, Ψ, hred, hJ, atlas⟩
  refine ⟨J, compIsotopy Φ Ψ, ?_, fun i => ?_, atlas⟩
  · change (Φ.H 1 ∘ Ψ.H 1) '' _ = _
    rwa [image_comp, hred]
  · change (Φ.H 1 ∘ Ψ.H 1) '' _ = _
    rw [image_comp, hJ, hc]

theorem presents_iff_of_isotopy {d d' : Diagram} {T : Set TraceSpace} (Φ : TopAmbientIsotopy)
    (hr : Φ.H 1 '' loopImage d.red = loopImage d'.red)
    (hc : ∀ i, Φ.H 1 '' loopImage (colored d i) = loopImage (colored d' i)) :
    Presents d T ↔ Presents d' T :=
  ⟨presents_of_isotopy Φ hr hc,
    presents_of_isotopy (invIsotopy Φ) (invIsotopy_image Φ hr) fun i => invIsotopy_image Φ (hc i)⟩

end Submission.Lib.MarkedHandles
