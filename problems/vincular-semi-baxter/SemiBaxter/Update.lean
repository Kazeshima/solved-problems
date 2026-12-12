import SemiBaxter.Prefix

/-! Label updates at a cut in the active-letter list. -/

noncomputable section
namespace SemiBaxter
open Classical Family

/-- Turn every entry through the last true into false, then stop. -/
def keep : Bits → Bits
  | [] => []
  | a :: w => (if true ∈ a :: w then [false] else []) ++ keep w

def update (f : Family) (l r : Bits) : Bits :=
  match f with
  | A => List.replicate (l.count true + 1) true ++ List.replicate r.length false
  | B => keep l ++ true :: r

theorem prefixB (p l r : Word) (z : ℕ) (hd : l.Disjoint r)
    (hz : Extreme B z (l ++ r)) : tags B p l (z :: r) = keep (tags B p l r) := by
  induction l generalizing p with
  | nil => simp [tags,keep]
  | cons x l ih =>
    rw [tags, tag_prefixB hd hz, ih (p ++ [x]) (fun _ ha => hd (.tail _ ha))
      (extreme_cons.mp hz).2, tags]
    by_cases h : active B p x (l ++ r)
    · rw [tag, if_pos h, List.singleton_append, keep]
      by_cases hg : true ∈ (if marked B p x (l ++ r) then true else false) ::
          tags B (p ++ [x]) l r
      · rw [if_pos hg, if_pos ⟨h,hg⟩]
      · rw [if_neg hg, if_neg (fun hx => hg hx.2)]
    · rw [tag, if_neg h, if_neg (fun hx => h hx.1), List.nil_append, List.nil_append]

theorem update_correct {f : Family} {z : ℕ} {l r : Word}
    (hd : (l ++ r).Nodup) (h : Extreme f z (l ++ r)) :
    tape f (l ++ z :: r) = update f (tags f [] l r) (tags f l r []) := by
  rw [tape_insert h]
  have hl := (extreme_append.mp h).1
  have hr := (extreme_append.mp h).2
  cases f with
  | A =>
    rw [update, prefixA [] l r z (by simpa using hl), suffixA l r z hr]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
  | B => rw [update, prefixB [] l r z (List.nodup_append.mp hd).2.2 h, suffixB l r z hr]

end SemiBaxter
