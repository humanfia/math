import Submission.Obl.Piccirillo__matchSplitRims.CapFamilies

namespace Submission.Obl.Piccirillo__matchSplitRims

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Lib.OrientedBraidClosure Lib.RibbonBoundary Lib.RibbonSurface
open Piccirillo__existsCollaredSliceDisk
open scoped ContDiff Topology

private noncomputable def reflection : Bool → Plane →L[ℝ] Plane
  | false => ContinuousLinearMap.id _ _
  | true => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem reflection_sq (b : Bool) (p : Plane) : reflection b (reflection b p) = p := by
  cases b <;> simp [reflection]

private theorem reflection_disk (b : Bool) {p : Plane} : reflection b p ∈ disk2 ↔ p ∈ disk2 := by
  cases b <;> simp [reflection, disk2]

private theorem reflection_unit (b : Bool) (s : ℝ) :
    reflection b (unitCircle s) = unitCircle (if b then -s else s) := by
  cases b <;> simp [reflection,unitCircle]

noncomputable def Cap.orient (C : Cap) (b : Bool) : Cap where
  map := C.map ∘ reflection b
  smooth := C.smooth.comp (reflection b).contDiff
  inj := C.inj.comp (LeftInverse.injective (reflection_sq b)).injOn (fun _ hp => (reflection_disk b).mpr hp)
  immersion x hx := by
    rw [fderiv_comp _ (C.smooth.differentiable (by simp) _) (reflection b).differentiableAt,
      (reflection b).fderiv]
    exact (C.immersion _ ((reflection_disk b).mpr hx)).comp (LeftInverse.injective (reflection_sq b))

theorem Cap.orient_disk (C : Cap) (b : Bool) : (C.orient b).disk = C.disk := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨reflection b p,(reflection_disk b).mpr hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨reflection b p,(reflection_disk b).mpr hp,congrArg C.map (reflection_sq b p)⟩

theorem Cap.orient_loop (C : Cap) (b : Bool) (t : ℝ) :
    (C.orient b).loop t = C.loop (if b then -t else t) := congrArg C.map (reflection_unit b t)

noncomputable def roundCap (a : ℝ) : Cap := by
  let f := fun p : Plane => mkR3 a p.1 p.2
  let g := fun z : R3 => (z 1,z 2)
  have hgf : LeftInverse g f := fun _ => rfl
  have hf : ContDiff ℝ ∞ f := by
    refine (contDiff_piLp _).mpr (fun i => ?_)
    fin_cases i
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
  exact ⟨f,hf,hgf.injective.injOn, fun x _ =>
    (Piccirillo__sliceOfTraceEmbedding.regularAt_of_leftInverse (g := g) hf.contDiffAt
      (by dsimp [g]; fun_prop) (Filter.Eventually.of_forall hgf)).inj⟩

theorem roundCap_first {a : ℝ} {p : R3} (hp : p ∈ (roundCap a).disk) : p 0 = a := by
  obtain ⟨_,_,rfl⟩ := hp
  rfl

/-- Far enough on the first coordinate axis, an entire row of parallel disks can be used
as destinations for a family of split caps. -/
theorem caps_to_remote {d : ℕ} {K : Set R3} (hK : IsCompact K) (hc : IsPreconnected Kᶜ)
    (A : Fin d → Cap) (ha : ∀ i, Disjoint (A i).disk K)
    (haa : Pairwise fun i j => Disjoint (A i).disk (A j).disk) :
    ∃ n : ℕ, ∀ q : ℕ, n ≤ q →
      ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id K ∧ ∀ (i : Fin d) (s : ℝ),
        H.H 1 ((A i).loop s) = mkR3 ((q+i.val+1 : ℕ) : ℝ) (unitCircle s).1 (unitCircle s).2 := by
  let S := K ∪ ⋃ i, (A i).disk
  have hs : IsCompact S := hK.union (isCompact_iUnion
    (fun i => Lib.SliceHandle.disk2_compact.image (A i).smooth.continuous))
  obtain ⟨b,hb⟩ := (hs.image (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine ⟨n,fun q hq => ?_⟩
  let B (i : Fin d) := roundCap ((q+i.val+1 : ℕ) : ℝ)
  have hout (i : Fin d) : Disjoint (B i).disk S := by
    apply disjoint_left.mpr
    intro p hp hpS
    have h := hb (mem_image_of_mem _ hpS)
    change p 0 ≤ b at h
    rw [roundCap_first hp] at h
    have : n ≤ q+i.val+1 := by omega
    exact hn.not_ge ((by exact_mod_cast this : (n : ℝ) ≤ ↑(q+i.val+1)).trans h)
  exact move_cap_family hK.isClosed hc A B ha (fun i => (hout i).mono_right subset_union_left) haa
    (fun i j hij => disjoint_left.mpr fun p hpi hpj => hij (Fin.ext (by
      have h := (roundCap_first hpi).symm.trans (roundCap_first hpj)
      have : q+i.val+1 = q+j.val+1 := by exact_mod_cast h
      omega)))
    (fun i j _ => (hout j).symm.mono_left (fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩)))


private theorem signed_unit (b : Bool) :
    SimpleLoop (fun t => unitCircle (if b then -t else t)) ∧
      range (fun t => unitCircle (if b then -t else t)) = circle1 := by
  constructor
  · simp_rw [← reflection_unit]
    exact unitCircle_simpleLoop.map (subset_univ _) (reflection b).continuous.continuousOn
      (LeftInverse.injective (reflection_sq b)).injOn
  · cases b
    · exact unitCircle_range
    · exact (neg_surjective.range_comp unitCircle).trans unitCircle_range

private theorem inner_clock (d : ℕ) (i : Fin d) (f : Plane → R3) (rev : Bool)
    (hc : ContinuousOn f (rim d)) (hi : InjOn f (rim d)) :
    SimpleLoop (rims d f rev (some i)) ∧ range (rims d f rev (some i)) = f '' (hole i '' circle1) := by
  let w (t : ℝ) := unitCircle (if !rev then -t else t)
  have hw := signed_unit (!rev)
  have he : rims d f rev (some i) = f ∘ hole i ∘ w := by cases rev <;> rfl
  rw [he]
  have hwr : range (hole i ∘ w) = hole i '' circle1 := by rw [range_comp, show range w = _ from hw.2]
  constructor
  · have hv := hw.1.map (subset_univ _) (Piccirillo__exciseMinimaOfMorseDisk.hole_smooth i).continuous.continuousOn
      (Piccirillo__exciseMinimaOfMorseDisk.hole_injective i).injOn
    exact hv.map (S := rim d) (hwr ▸ (fun _ hp => Or.inr (mem_iUnion.mpr ⟨i,hp⟩))) hc hi
  · rw [range_comp, hwr]

theorem park_rims (d : ℕ) (f : Plane → R3) (rev : Bool) (N : ℕ)
    (hc : ContinuousOn f (rim d)) (hi : InjOn f (rim d)) (hs : SplitInnerRims d f)
    (hp : IsPreconnected (f '' circle1)ᶜ) :
    ∃ q : ℕ, N ≤ q ∧ ∃ A : TopAmbientIsotopy, EqOn (A.H 1) id (f '' circle1) ∧
      ∀ i : Fin d, Carries (A.H 1) (rims d f rev (some i))
        (fun t => mkR3 ((q + i.val + 1 : ℕ) : ℝ) (unitCircle t).1 (unitCircle t).2) := by
  obtain ⟨cap,hcap,hdis⟩ := hs
  let C (i : Fin d) : Cap := ⟨cap i,(hcap i).1,(hcap i).2.1,(hcap i).2.2.1⟩
  have hex (i : Fin d) : ∃ b : Bool, Carries id ((C i).orient b).loop (rims d f rev (some i)) := by
    have h := inner_clock d i f rev hc hi
    obtain ⟨b,hb⟩ := carries_of_range_eq (C i).simpleLoop h.1
      (((C i).loop_range.trans (hcap i).2.2.2.1).trans h.2.symm)
    exact ⟨b,by rwa [show ((C i).orient b).loop =
      (fun t => (C i).loop (if b then -t else t)) from funext ((C i).orient_loop b)]⟩
  choose b hb using hex
  let D (i : Fin d) := (C i).orient (b i)
  have hd (i : Fin d) : (D i).disk = cap i '' disk2 := (C i).orient_disk _
  have hk := circle_compact.image_of_continuousOn (hc.mono (subset_union_left (s := circle1)))
  obtain ⟨n,hn⟩ := caps_to_remote hk hp D (fun i => hd i ▸ (hcap i).2.2.2.2)
    (fun i j hij => by simpa only [hd] using hdis hij)
  let q := max N n
  obtain ⟨A,hA,ha⟩ := hn q (le_max_right ..)
  refine ⟨q,le_max_left ..,A,hA,fun i => ?_⟩
  obtain ⟨s,hs,he⟩ := hb i
  refine ⟨s.symm,fun t => s.injective ?_,fun t => ?_⟩
  · simp [hs]
  · have he' : (D i).loop (s.symm t) = rims d f rev (some i) t := by
      simpa [D] using he (s.symm t)
    exact (congrArg (A.H 1) he'.symm).trans (ha i _)

end Submission.Obl.Piccirillo__matchSplitRims
