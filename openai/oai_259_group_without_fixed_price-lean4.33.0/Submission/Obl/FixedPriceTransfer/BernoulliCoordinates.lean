import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Probability.Independence.InfinitePi

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set

variable {G Γ : Type*} [Group G] [Group Γ]

/-- Left multiplication by the embedded group partitions the ambient group into right cosets. -/
def embeddingOrbitSetoid (ι : G →* Γ) : Setoid Γ where
  r x y := ∃ g : G, ι g * x = y
  iseqv := {
    refl := fun x => ⟨1, by simp⟩
    symm := by
      rintro x y ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp⟩
    trans := by
      rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by simp [mul_assoc]⟩ }

/-- A representative for the embedded-group coset of an ambient coordinate. -/
noncomputable def cosetRep (ι : G →* Γ) (h : Γ) : Γ :=
  (Quotient.mk (embeddingOrbitSetoid ι) h).out

theorem exists_mul_cosetRep (ι : G →* Γ) (h : Γ) :
    ∃ g : G, ι g * cosetRep ι h = h := by
  exact Quotient.exact (Quotient.out_eq' (Quotient.mk (embeddingOrbitSetoid ι) h))

/-- The embedded-group coordinate relative to the chosen coset representative. -/
noncomputable def cosetCoordinate (ι : G →* Γ) (h : Γ) : G :=
  (exists_mul_cosetRep ι h).choose

theorem cosetCoordinate_mul_rep (ι : G →* Γ) (h : Γ) :
    ι (cosetCoordinate ι h) * cosetRep ι h = h :=
  (exists_mul_cosetRep ι h).choose_spec

theorem cosetRep_mul (ι : G →* Γ) (g : G) (h : Γ) :
    cosetRep ι (ι g * h) = cosetRep ι h := by
  unfold cosetRep
  congr 1
  apply Quotient.sound
  exact ⟨g⁻¹, by simp⟩

theorem cosetCoordinate_mul (ι : G →* Γ) (hι : Function.Injective ι) (g : G) (h : Γ) :
    cosetCoordinate ι (ι g * h) = g * cosetCoordinate ι h := by
  apply hι
  apply mul_right_cancel (b := cosetRep ι h)
  rw [← cosetRep_mul ι g h, cosetCoordinate_mul_rep, cosetRep_mul,
    map_mul, mul_assoc, cosetCoordinate_mul_rep]

/-- Distinct ambient coordinates remain distinct after recording the group coordinate
and the coset representative. -/
theorem cosetCoordinates_injective (ι : G →* Γ) :
    Function.Injective (fun h : Γ => (cosetCoordinate ι h, cosetRep ι h)) := by
  intro h h' heq
  have ha : cosetCoordinate ι h = cosetCoordinate ι h' := congrArg Prod.fst heq
  have hb : cosetRep ι h = cosetRep ι h' := congrArg Prod.snd heq
  rw [← cosetCoordinate_mul_rep ι h, ← cosetCoordinate_mul_rep ι h', ha, hb]

/-- Read ambient Bernoulli coordinates from a product indexed by the embedded group
with one independent coordinate for each possible coset representative. -/
noncomputable def ambientName (ι : G →* Γ) {Ω : Type*} (x : G → Γ → Ω) (h : Γ) : Ω :=
  x (cosetCoordinate ι h) (cosetRep ι h)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_ambientName (ι : G →* Γ) :
    Measurable (ambientName (Ω := Ω) ι) := by
  exact measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _))

/-- Redundant base coordinates do not affect the ambient Bernoulli law. -/
theorem ambientName_map_infinitePi (ι : G →* Γ) (P : Measure Ω) [IsProbabilityMeasure P] :
    (Measure.infinitePi (fun _ : G => Measure.infinitePi (fun _ : Γ => P))).map
      (ambientName ι) = Measure.infinitePi (fun _ : Γ => P) := by
  rw [← Measure.infinitePi_map_curry (fun (_ : G) (_ : Γ) => P),
    Measure.map_map (measurable_ambientName ι) (by fun_prop)]
  exact Measure.map_infinitePi_infinitePi_of_inj (cosetCoordinates_injective ι)

/-- Pulling back an ambient finite-coordinate event still uses only finitely many
embedded-group coordinates. -/
theorem ambientName_preimage_measurableCylinders (ι : G →* Γ)
    {E : Set (Γ → Ω)} (hE : E ∈ measurableCylinders (fun _ : Γ => Ω)) :
    ambientName ι ⁻¹' E ∈ measurableCylinders (fun _ : G => Γ → Ω) := by
  classical
  obtain ⟨F, T, hT, rfl⟩ := (mem_measurableCylinders E).1 hE
  let F' := F.image (cosetCoordinate ι)
  let r : (F' → Γ → Ω) → (F → Ω) := fun x h =>
    x ⟨cosetCoordinate ι h, Finset.mem_image_of_mem _ h.property⟩ (cosetRep ι h)
  have hr : Measurable r := by
    exact measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _))
  refine (mem_measurableCylinders _).2 ⟨F', r ⁻¹' T, hT.preimage hr, ?_⟩
  rfl

end Submission.Obl.FixedPriceTransfer
