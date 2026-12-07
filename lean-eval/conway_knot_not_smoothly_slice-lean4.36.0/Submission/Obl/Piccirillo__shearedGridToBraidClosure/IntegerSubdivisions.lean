import Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerTracks
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.Subdivisions

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerSubdivisions

open Set IntegerTracks Submission.Lib.KirbyBands Subdivisions

private def ratio (a b c : Vec) : ℤ × ℤ :=
  let p := if a.x ≠ c.x then (b.x-a.x,c.x-a.x)
    else if a.y ≠ c.y then (b.y-a.y,c.y-a.y)
    else (b.z-a.z,c.z-a.z)
  if p.2 < 0 then (-p.1,-p.2) else p

/-- Test on numerators. The middle vertex must be on the closed interval
in the chosen coordinate and have the same interpolation ratio in all three. -/
def between (a b c : Vec) : Bool :=
  let (n,d) := ratio a b c
  decide (0 < d ∧ 0 ≤ n ∧ n ≤ d ∧
    (d-n)*a.x+n*c.x = d*b.x ∧ (d-n)*a.y+n*c.y = d*b.y ∧ (d-n)*a.z+n*c.z = d*b.z)

private theorem affine_coord {a b c n d : ℤ} {s : ℕ}
    (hd : 0 < d) (hs : 0 < s) (h : (d-n)*a+n*c = d*b) :
    (1-(n:ℚ)/d)*((a:ℚ)/s) + ((n:ℚ)/d)*((c:ℚ)/s) = (b:ℚ)/s := by
  have hq : ((d:ℚ)-n)*a+n*c = (d:ℚ)*b := by exact_mod_cast h
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have hs' : (s : ℚ) ≠ 0 := by positivity
  field_simp [hd',hs']
  linear_combination hq

theorem split {s : ℕ} (hs : 0 < s) (a b c : Vec) (h : between a b c = true) :
    segment ℚ (a.point s) (b.point s) ∪ segment ℚ (b.point s) (c.point s) =
      segment ℚ (a.point s) (c.point s) := by
  obtain ⟨n,d,eq⟩ : ∃ n d, ratio a b c = (n,d) := ⟨_,_,rfl⟩
  simp only [between,eq,decide_eq_true_eq] at h
  obtain ⟨hd,hn,hnd,hx,hy,hz⟩ := h
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  apply split_at_affine ((n:ℚ)/d)
  · exact ⟨div_nonneg (by exact_mod_cast hn) hd'.le,
      (div_le_one hd').mpr (by exact_mod_cast hnd)⟩
  · ext i
    fin_cases i
    · exact affine_coord hd hs hx
    · exact affine_coord hd hs hy
    · exact affine_coord hd hs hz

def equalScaled (s t : ℕ) (a b : Vec) : Bool :=
  decide (a.x*t = b.x*s ∧ a.y*t = b.y*s ∧ a.z*t = b.z*s)

private theorem points_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) {a b : Vec}
    (h : equalScaled s t a b = true) : a.point s = b.point t := by
  obtain ⟨hx,hy,hz⟩ := of_decide_eq_true h
  have coord {i j : ℤ} (hc : i*t = j*s) : (i : ℚ)/s = (j : ℚ)/t :=
    (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hc)
  ext i
  fin_cases i
  · exact coord hx
  · exact coord hy
  · exact coord hz

def agree (s t : ℕ) : List Vec → List Vec → Bool
  | [], [] => true
  | u :: us, v :: vs => equalScaled s t u v && agree s t us vs
  | _, _ => false

private theorem maps_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (us vs : List Vec)
    (h : agree s t us vs = true) :
    us.map (fun a => a.point s) = vs.map (fun b => b.point t) := by
  induction us generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨hv,hr⟩ := Bool.and_eq_true_iff.mp h
      simp only [List.map_cons, points_eq hs ht hv, ih vs hr]

theorem locus_of_compact_match {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (us vs : List Vec)
    (h : agree s t (compact between us) (compact between vs) = true) :
    locus (us.map (fun a => a.point s)) = locus (vs.map (fun b => b.point t)) := by
  rw [locus_compact _ between (split hs), locus_compact (fun a => a.point t) between (split ht),
    maps_eq hs ht _ _ h]

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerSubdivisions
