import PoweredCatalan.Marked

/-! Equality with every early flag prescribed. It is necessary at this
point to forget the arity, as deleting a marked root can change it. -/

noncomputable section
namespace PoweredCatalan
open Finset

def emptyWeight (f : Weigh) : Weigh := fun d l b _ => f d l b ∅

def chooseWeight (x : ℕ) (f : Weigh) : Weigh := fun d l b m =>
  if h : m.Nonempty then
    if x = Classical.choose h then f d l b m - f d l b ∅ else 0
  else 0

theorem distribute (f : Weigh) (d l b : ℕ) (m u : Finset ℕ) (hm : m ⊆ u) :
    f d l b m = emptyWeight f d l b m +
      ∑ x ∈ u, point x (chooseWeight x f) d l b m := by
  by_cases h : m.Nonempty
  · have hh := Classical.choose_spec h
    rw [sum_eq_single_of_mem (Classical.choose h) (hm hh)]
    · simp [emptyWeight,point,hh,chooseWeight,h]
    · intro y _ hne
      simp [point,chooseWeight,h,hne]
  · have he := not_nonempty_iff_eq_empty.mp h
    simp [he,point,emptyWeight]

theorem expect_split (M c : ℕ) (a : Word) (f : Weigh) :
    expect M c a f = expect M c a (emptyWeight f) +
      ∑ x ∈ a.toFinset, expect M c a (point x (chooseWeight x f)) := by
  unfold expect
  rw [sum_comm (s:=a.toFinset),← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  have he := (mem_starts.mp hw).1
  have hh : marks M c w ⊆ a.toFinset := by rw [← he]; exact flags_subset _ _
  exact distribute _ _ _ _ _ _ hh

theorem forget_marks {M : ℕ} {a : Word} (ha : Alphabet M a) (f : Weigh) :
    expect M 1 a (emptyWeight f) = expect M 0 a (emptyWeight f) := by
  simpa only [expect,sample,starts_one,starts_zero,threshold,marks,
    emptyWeight, Nat.one_ne_zero,if_false,if_true,Nat.add_zero] using
    swap_pivot ha (fun d _ l b => f d l b ∅)

theorem swap_flags {M : ℕ} {a : Word} (ha : Alphabet M a) (f : Weigh) :
    expect M 1 a f = expect M 0 a f := by
  suffices hh : ∀ n : ℕ, ∀ b : Word, b.length = n → Alphabet M b →
      ∀ g : Weigh, expect M 1 b g = expect M 0 b g from hh _ _ rfl ha f
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb h g
    rw [expect_split M 1,expect_split M 0,forget_marks h]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro x hx
    obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hx)
    rw [marked_sum h,marked_sum h]
    have hs : (p++r).Sublist (p++x::r) :=
      List.Sublist.append_left (List.sublist_cons_self x r) p
    exact ih _ (by simp at hb; simp; omega) (p++r) rfl (h.sub hs) _

/-- The right-hand component allows arbitrary tests of the threshold,
the two counts and its entire set of early unary marks. -/
theorem right_flags {M : ℕ} {a : Word} (ha : Alphabet M a) (f : Weigh) :
    ∑ w ∈ closed a, f (pivot M w) (adds w + nonempty a) (ticks w)
      (flags (pivot M w) w) =
    ∑ w ∈ paths 0 a, f (stop M w) (adds w) (ticks w + nonempty a)
      (flags (stop M w) w) := by
  simpa [expect,sample,threshold,marks] using swap_flags ha f

end PoweredCatalan
