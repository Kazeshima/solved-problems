import Marker.Charge

/-!
# A lower bound uniform over representations

Split any mask at the indicated inserted letter. The two gap counts
are computed outwards, with the right part read in reverse. Each
side charges the marker once, so the sum overcounts by one.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r v w : List α} {p q : Nat} {m : Mask α}

private theorem starts_two (b c d : Bool) (x y : α) (m : Mask α) :
    starts b (m++[(c,x),(d,y)]) = starts b (m++[(c,x)]) + toll c d := by
  induction m generalizing b with
  | nil => simp [starts]
  | cons g m ih =>
    obtain ⟨e,z⟩ := g
    simp [starts,ih,Nat.add_assoc]

theorem starts_rev (b : Bool) (x : α) (m : Mask α) :
    starts false (m.reverse++[(b,x)]) = starts b m + toll false b := by
  induction m generalizing b x with
  | nil => simp [starts]
  | cons g m ih =>
    obtain ⟨c,z⟩ := g
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,starts_two,ih,starts]
    cases c <;> cases b <;> simp [toll] <;> omega

theorem inserted_focus (hu : ins m = l++y::r) :
    ∃ a b, m = a++(true,y)::b ∧ ins a = l ∧ ins b = r := by
  induction m generalizing l with
  | nil => simp [ins] at hu
  | cons g m ih =>
    obtain ⟨c,z⟩ := g
    cases c with
    | false =>
      obtain ⟨a,b,rfl,rfl,rfl⟩ := ih hu
      exact ⟨(false,z)::a,b,rfl,rfl,rfl⟩
    | true =>
      cases l with
      | nil =>
        change z::ins m = y::r at hu
        obtain ⟨rfl,rfl⟩ := List.cons.inj hu
        exact ⟨[],m,rfl,rfl,rfl⟩
      | cons t l =>
        change z::ins m = t::(l++y::r) at hu
        obtain ⟨rfl,he⟩ := List.cons.inj hu
        obtain ⟨a,b,rfl,rfl,rfl⟩ := ih he
        exact ⟨(true,z)::a,b,rfl,rfl,rfl⟩

theorem marked_lower (hu : ins m = run x p++[y]++run x q)
    (hv : base m = v) (hw : showWord m = w) :
    ∃ l r s t d e, v = l++r.reverse ∧ w = s++y::t.reverse ∧
      Expansion x l s p d ∧ Expansion x r t q e ∧ d+e+1 ≤ starts false m := by
  obtain ⟨a,b,rfl,ha,hb⟩ := inserted_focus (y:=y) (l:=run x p)
    (r:=run x q) (by simpa using hu)
  have hr : ins b.reverse = run x q := by
    simpa [ins] using congrArg List.reverse hb
  obtain ⟨d,hd⟩ := (show Weave (run x p) (base a) (showWord a) by
    rw [← ha]; exact mask_weave a).expand
  obtain ⟨e,he⟩ := (show Weave (run x q) (base b.reverse) (showWord b.reverse) by
    rw [← hr]; exact mask_weave b.reverse).expand
  refine ⟨_,_,_,_,d,e,?_,?_,hd,he,?_⟩
  · simpa [base] using hv.symm
  · simpa using hw.symm
  · have h₁ := hd.lower (m:=a) (n:=[(true,y)]) rfl rfl
      (fun z hz => run_mem (ha ▸ hz)) (by simp [ins])
    have h₂ := he.lower (m:=b.reverse) (n:=[(true,y)]) rfl rfl
      (fun z hz => run_mem (hr ▸ hz)) (by simp [ins])
    rw [starts_rev,show toll false true = 1 by rfl] at h₂
    rw [starts_mark]
    omega

end Hughes.Gap
