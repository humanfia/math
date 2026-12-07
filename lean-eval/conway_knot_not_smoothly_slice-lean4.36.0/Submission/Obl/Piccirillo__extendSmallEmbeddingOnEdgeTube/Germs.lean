import Mathlib

namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube

open Set Filter Topology Function

abbrev E := Fin 3 → ℝ
abbrev Field (X : Type*) := ℕ → X → X

variable {X : Type*} [TopologicalSpace X]

/-- Space and the sequence index vary independently near the limiting slice. -/
abbrev near (x : X) : Filter (ℕ × X) := atTop ×ˢ 𝓝 x

def liftField (f : Field X) (p : ℕ × X) : ℕ × X := (p.1, f p.1 p.2)

theorem near_local {x : X} {P : ℕ → X → Prop}
    (h : ∀ᶠ p in near x, P p.1 p.2) :
    ∀ᶠ p in near x, ∀ᶠ z in 𝓝 p.2, P p.1 z := by
  obtain ⟨s,hs,t,ht,H⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨s,hs,_,eventually_eventually_nhds.mpr ht,
    fun {_} hn {_} hy => hy.mono (fun _ hz => H hn hz)⟩

theorem near_compact {K : Set X} (hc : IsCompact K) {P : ℕ → X → Prop}
    (H : ∀ x ∈ K, ∀ᶠ p in near x, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  have h : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝ˢ K, P p.1 p.2 := by
    simpa only [← eventually_iSup, ← hc.prod_nhdsSet_eq_biSup] using H
  exact h.curry.mono fun _ hn => hn.self_of_nhdsSet

structure Change (X : Type*) where
  f : Field X
  g : Field X

namespace Change

def refl : Change X := ⟨fun _ => id, fun _ => id⟩
def symm (a : Change X) : Change X := ⟨a.g,a.f⟩
def trans (a b : Change X) : Change X := ⟨fun n => b.f n ∘ a.f n, fun n => a.g n ∘ b.g n⟩

/-- Inverse local homeomorphisms for large indices in a neighborhood of a point.
Both the forward and the inverse maps converge to the indicated base points. -/
structure At (a : Change X) (x y : X) : Prop where
  toLim : Tendsto (liftField a.f) (near x) (near y)
  invLim : Tendsto (liftField a.g) (near y) (near x)
  toCont : ∀ᶠ p in near x, ContinuousAt (a.f p.1) p.2
  invCont : ∀ᶠ p in near y, ContinuousAt (a.g p.1) p.2
  leftInv : ∀ᶠ p in near x, a.g p.1 (a.f p.1 p.2) = p.2
  rightInv : ∀ᶠ p in near y, a.f p.1 (a.g p.1 p.2) = p.2

theorem refl_at (x : X) : (refl : Change X).At x x :=
  ⟨tendsto_id, tendsto_id, .of_forall fun _ => continuousAt_id,
    .of_forall fun _ => continuousAt_id, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩

theorem At.symm {a : Change X} {x y : X} (h : a.At x y) : a.symm.At y x :=
  ⟨h.invLim,h.toLim,h.invCont,h.toCont,h.rightInv,h.leftInv⟩

theorem At.trans {a b : Change X} {x y z : X} (h : a.At x y) (k : b.At y z) :
    (a.trans b).At x z := by
  refine ⟨k.toLim.comp h.toLim, h.invLim.comp k.invLim, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.toCont,h.toLim k.toCont] with p hp hq
    change ContinuousAt (b.f p.1) (a.f p.1 p.2) at hq
    exact hq.comp hp
  · filter_upwards [k.invCont,k.invLim h.invCont] with p hp hq
    change ContinuousAt (a.g p.1) (b.g p.1 p.2) at hq
    exact hq.comp hp
  · filter_upwards [h.leftInv,h.toLim k.leftInv] with p hp hq
    change b.g p.1 (b.f p.1 (a.f p.1 p.2)) = a.f p.1 p.2 at hq
    change a.g _ (b.g _ (b.f _ (a.f _ _))) = _
    rw [hq]; exact hp
  · filter_upwards [k.rightInv,k.invLim h.rightInv] with p hp hq
    change a.f p.1 (a.g p.1 (b.g p.1 p.2)) = b.g p.1 p.2 at hq
    change b.f _ (a.f _ (a.g _ (b.g _ _))) = _
    rw [hq]; exact hp

def ofHomeo (e : X ≃ₜ X) : Change X := ⟨fun _ => e, fun _ => e.symm⟩

theorem homeo_at (e : X ≃ₜ X) (x : X) : (ofHomeo e).At x (e x) :=
  ⟨tendsto_fst.prodMk (e.continuous.continuousAt.tendsto.comp tendsto_snd),
    tendsto_fst.prodMk ((show Tendsto e.symm (𝓝 (e x)) (𝓝 x) by
      simpa using (e.symm.continuous.continuousAt (x := e x)).tendsto).comp tendsto_snd),
    .of_forall fun _ => e.continuous.continuousAt, .of_forall fun _ => e.symm.continuous.continuousAt,
    .of_forall fun _ => e.symm_apply_apply _, .of_forall fun _ => e.apply_symm_apply _⟩

/-- Two full representatives agree, in both directions, at the limiting identity germ. -/
def Same (a b : Change X) (x : X) : Prop :=
  (∀ᶠ p in near x, a.f p.1 p.2 = b.f p.1 p.2) ∧
  (∀ᶠ p in near x, a.g p.1 p.2 = b.g p.1 p.2)

theorem same_self (a : Change X) (x : X) : Same a a x := ⟨.of_forall fun _ => rfl,.of_forall fun _ => rfl⟩
theorem Same.symm {a b : Change X} {x : X} (h : Same a b x) : Same b a x :=
  ⟨h.1.mono fun _ => Eq.symm,h.2.mono fun _ => Eq.symm⟩
theorem Same.trans {a b c : Change X} {x : X} (h : Same a b x) (k : Same b c x) : Same a c x :=
  ⟨h.1.mp (k.1.mono fun _ h₂ h₁ => h₁.trans h₂),h.2.mp (k.2.mono fun _ h₂ h₁ => h₁.trans h₂)⟩

theorem At.congr {a b : Change X} {x : X} (ha : a.At x x) (h : Same b a x) : b.At x x := by
  have key (f g : Field X) (H : ∀ᶠ p in near x, f p.1 p.2 = g p.1 p.2) :
      liftField f =ᶠ[near x] liftField g := H.mono fun p he => Prod.ext (by rfl) (show f p.1 p.2 = g p.1 p.2 from he)
  refine ⟨ha.toLim.congr' (key _ _ h.1).symm,ha.invLim.congr' (key _ _ h.2).symm,?_,?_,?_,?_⟩
  · filter_upwards [ha.toCont,near_local (P := fun n y => b.f n y = a.f n y) h.1] with p hc he using hc.congr (Filter.EventuallyEq.symm he)
  · filter_upwards [ha.invCont,near_local (P := fun n y => b.g n y = a.g n y) h.2] with p hc he using hc.congr (Filter.EventuallyEq.symm he)
  · filter_upwards [ha.leftInv,h.1,ha.toLim h.2] with p hinv hf hg
    exact (congrArg (b.g _) hf).trans (hg.trans hinv)
  · filter_upwards [ha.rightInv,h.2,ha.invLim h.1] with p hinv hg hf
    exact (congrArg (b.f _) hg).trans (hf.trans hinv)

theorem same_of_forward {a b : Change X} {x : X} (ha : a.At x x) (hb : b.At x x)
    (hf : ∀ᶠ p in near x, a.f p.1 p.2 = b.f p.1 p.2) : Same a b x := by
  refine ⟨hf,?_⟩
  filter_upwards [ha.rightInv,ha.invLim hf,ha.invLim hb.leftInv] with p hr he hl
  change b.g p.1 (b.f p.1 (a.g p.1 p.2)) = a.g p.1 p.2 at hl
  change a.f p.1 (a.g p.1 p.2) = b.f p.1 (a.g p.1 p.2) at he
  rw [← he,hr] at hl
  exact hl.symm

theorem isOpen_same (a b : Change X) : IsOpen {x | Same a b x} := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hf,hg⟩
  obtain ⟨s,hs,t,ht,H⟩ := eventually_prod_iff.mp hf
  obtain ⟨u,hu,v,hv,I⟩ := eventually_prod_iff.mp hg
  filter_upwards [eventually_eventually_nhds.mpr ht,eventually_eventually_nhds.mpr hv] with y hy hz
  exact ⟨eventually_prod_iff.mpr ⟨s,hs,t,hy,H⟩,eventually_prod_iff.mpr ⟨u,hu,v,hz,I⟩⟩

end Change
end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
