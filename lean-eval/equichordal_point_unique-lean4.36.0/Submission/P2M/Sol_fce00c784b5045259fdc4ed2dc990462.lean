import Submission.P2M.Context_741e18be96414d5fa9c5f2f0b4d6b0a6
import Mathlib.Topology.Connected.Clopen
                                        

open Topology Filter Set

set_option autoImplicit false

theorem _root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (s : Set X) (hdense : Dense s)
    (hlocal : ∀ x ∉ s, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ s)) :
    IsPreconnected s := by
  intro u v hu hv hcover hsu hsv
  by_contra hnone
  have hbad (x : X) (hxs : x ∈ s) (hxu : x ∈ u) (hxv : x ∈ v) : False :=
    hnone ⟨x, hxs, hxu, hxv⟩
  have hclosures : ∀ x, x ∈ closure (s ∩ u) → x ∈ closure (s ∩ v) → False := by
    intro x hxu hxv
    by_cases hxs : x ∈ s
    · rcases hcover hxs with hxu' | hxv'
      · obtain ⟨y, hyu, hys, hyv⟩ := mem_closure_iff.mp hxv u hu hxu'
        exact hbad y hys hyu hyv
      · obtain ⟨y, hyv, hys, hyu⟩ := mem_closure_iff.mp hxu v hv hxv'
        exact hbad y hys hyu hyv
    · obtain ⟨U, hU, hUconn⟩ := hlocal x hxs
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
      obtain ⟨y, hyV, hys, hyu⟩ := mem_closure_iff.mp hxu V hVo hxV
      obtain ⟨z, hzV, hzs, hzv⟩ := mem_closure_iff.mp hxv V hVo hxV
      obtain ⟨w, ⟨hwU, hws⟩, hwu, hwv⟩ := hUconn u v hu hv
        (fun w hw => hcover hw.2) ⟨y, ⟨hVU hyV, hys⟩, hyu⟩
        ⟨z, ⟨hVU hzV, hzs⟩, hzv⟩
      exact hbad w hws hwu hwv
  have hcover' : (univ : Set X) ⊆ closure (s ∩ u) ∪ closure (s ∩ v) := by
    rw [← closure_union, ← hdense.closure_eq]
    apply closure_mono
    intro x hx
    rcases hcover hx with hxu | hxv
    · exact Or.inl ⟨hx, hxu⟩
    · exact Or.inr ⟨hx, hxv⟩
  obtain ⟨x, _, hxu, hxv⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ : IsPreconnected (univ : Set X))
    (closure (s ∩ u)) (closure (s ∩ v)) isClosed_closure isClosed_closure hcover'
    (by simpa only [univ_inter] using hsu.mono subset_closure)
    (by simpa only [univ_inter] using hsv.mono subset_closure)
  exact hclosures x hxu hxv

