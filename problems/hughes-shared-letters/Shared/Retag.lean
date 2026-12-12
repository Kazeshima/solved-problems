import Shared.Runs

/-!
The local change D E F E to E D E F. The two E copies exchange
their role as needed to respect both source words.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {d e f : List α} {l r : Mask α}

def low (d e f : List α) (s t : Bool) :=
  ink s d ++ ink t (e++f) ++ ink (!t) e

def high (d e f : List α) (s t : Bool) :=
  ink (!s) e ++ ink s (d++e) ++ ink t f

@[simp] theorem low_words (d e f : List α) (s t : Bool) :
    showWord (low d e f s t) = d++e++f++e := by simp [low]

@[simp] theorem high_words (d e f : List α) (s t : Bool) :
    showWord (high d e f s t) = e++d++e++f := by simp [high]

@[simp] theorem high_read (a s t : Bool) (d e f : List α) :
    readSide a (high d e f s t) = readSide a (low d e f s t) := by
  cases a <;> cases s <;> cases t <;> simp [high,low]

theorem high_walk (hd : d ≠ []) (he : e ≠ []) (f : List α) (a s t b : Bool) :
    walk a (high d e f s t) b ≤ walk a (low d e f s t) b + 2 := by
  unfold high low
  have ha := ch_le a (!s)
  have hc := ch_le s b
  have ht := ch_le t b
  by_cases hf : f = []
  · subst f
    simp only [List.append_nil,ink_nil,List.append_assoc,walk_prefix hd,walk_prefix he,
      walk_ink hd,walk_ink he,walk_ink (show d++e ≠ [] by simp [hd]),ch_not,ch_not']
    omega
  · rw [List.append_assoc,List.append_assoc (ink s d)]
    rw [walk_prefix he,walk_prefix (show d++e ≠ [] by simp [hd]),walk_ink hf,
      walk_prefix hd,walk_prefix (show e++f ≠ [] by simp [he]),walk_ink he]
    rw [ch_not,ch_not']
    omega

theorem retag (hd : d ≠ []) (he : e ≠ []) (f : List α) (s t : Bool)
    (l r : Mask α) (i j : Bool) :
    walk i (l++high d e f s t++r) j ≤
       walk i (l++low d e f s t++r) j + 2 := by
  rw [walk_mid,walk_mid]
  have := high_walk hd he f (tl i l) s t (Shared.hd r j)
  omega

end Hughes.Gap.Shared
