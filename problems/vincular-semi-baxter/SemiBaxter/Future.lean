import SemiBaxter.Wilf

/-!
The beginning gap in family A and the end gap in family B are always
available. At either of these cuts the entire old label is forgotten
except for its length. Both new labels have exactly the same response
at every future depth.
-/

noncomputable section
namespace SemiBaxter
open Family Side
open List (replicate)

def boundary (f : Family) (z : ℕ) (w : Word) : Word :=
  match f with
  | A => z :: w
  | B => w ++ [z]

def reset (f : Family) (k : ℕ) : Bits :=
  match f with
  | A => encodeA (1,k)
  | B => encodeB [k]

def predict (f : Family) (d : ℕ) (w : Word) : Poly :=
  walk (nextBits f) List.length d (tape f w)

def J (d : ℕ) : Poly →ₗ[ℤ] Poly :=
  Finsupp.linearCombination ℤ (fun k : ℕ => output d (R * X * C * X ^ k * e))

theorem boundary_mem (f : Family) (s : Side) (z : ℕ) (w : Word) :
    boundary f z w ∈ children f s z w := by
  rw [child_mem]
  cases f with
  | A =>
    refine ⟨[],w,rfl,?_,rfl⟩
    cases s with
    | after => exact legal_after_nil
    | before =>
      rintro x b rfl
      exact marked_active (by simp [marked])
  | B =>
    refine ⟨w,[],(List.append_nil _).symm,?_,rfl⟩
    cases s with
    | before => exact legal_before_nil
    | after =>
      rintro a x rfl
      exact marked_active (by simp [marked])

theorem last_mark (p w : Word) :
    tags B p w [] = [] ∨ ∃ u, tags B p w [] = u ++ [true] := by
  induction w using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton w x _ =>
    right
    rw [tags_append]
    refine ⟨tags B p w [x],?_⟩
    have hh : marked B (p ++ w) x [] := by simp [marked]
    simp only [tags, List.nil_append, tag_marked hh, List.append_nil]

theorem keep_tape (w : Word) : keep (tape B w) = replicate (score B w) false := by
  unfold score tape
  rcases last_mark [] w with hw | ⟨u,hw⟩
  · rw [hw]; rfl
  · rw [hw, keep_last u []]
    simp [keep]

theorem boundary_reset {f : Family} {w : Word} {z : ℕ}
    (hd : w.Nodup) (hz : Extreme f z w) :
    tape f (boundary f z w) = reset f (score f w) := by
  cases f with
  | A =>
    have hh := update_correct (f := A) (z := z) (l := []) (r := w) hd hz
    simpa [boundary, reset, score, tape, encodeA, update, tags] using hh
  | B =>
    have hh := update_correct (f := B) (z := z) (l := w) (r := [])
      (by simpa using hd) (by simpa using hz)
    change tape B (w ++ [z]) = _
    rw [hh, update, tags, reset, encodeB, encodeB]
    exact congrArg (· ++ [true]) (keep_tape w)

theorem walk_code {α : Type} (F : α → List α) (size : α → ℕ) (encode : α → Bits)
    (x : α) (f : Family) (d : ℕ) (hs : ∀ a, (encode a).length = size a)
    (hu : ∀ a, nextBits f (encode a) = (F a).map encode) :
    walk (nextBits f) List.length d (encode x) = walk F size d x := by
  rw [← layer_walk, ← layer_walk F, layer_map F (nextBits f) encode hu, List.map_map]
  simp only [Function.comp_def,hs]

theorem reset_future (f : Family) (k d : ℕ) :
    walk (nextBits f) List.length d (reset f k) = J d (mon k) := by
  rw [J, mon, Finsupp.linearCombination_single, one_smul]
  cases f with
  | A =>
    rw [reset, walk_code nextA sizeA encodeA _ _ _ encodeA_length encodeA_step,
      solution _ _ _ answerA_rule]
    simp [answerA, YA, ZA]
  | B =>
    rw [reset, walk_code nextB mass encodeB _ _ _ encodeB_length encodeB_step,
      solution _ _ _ answerB_rule]
    simp [answerB, Z]

theorem boundary_future {f : Family} {z : ℕ} {w : Word} (hd : w.Nodup)
    (hz : Extreme f z w) (d : ℕ) :
    predict f d (boundary f z w) = J d (predict f 0 w) := by
  rw [predict, boundary_reset hd hz, reset_future]
  rfl

theorem predict_sum {f : Family} {z : ℕ} {w : Word} (hd : w.Nodup)
    (hz : Extreme f z w) (s : Side) (d : ℕ) :
    ((children f s z w).map (predict f d)).sum = predict f (d+1) w := by
  change ((children f s z w).map (predict f d)).sum = walk _ _ (d+1) _
  rw [walk, ← children_track s hd hz, List.map_map]
  rfl

end SemiBaxter
