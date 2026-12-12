import NoGap.Mask

/-!
# Disjoint transitions

Apart u v says that no factor xy with x and y different occurs
in both words. Arbitrarily many shared isolated letters are allowed.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α}

def Edge (x y : α) (u : List α) := ∃ l r, u = l++x::y::r
def Apart (u v : List α) := ∀ ⦃x y⦄, Edge x y u → Edge x y v → x = y

theorem Edge.pre (h : Edge x y v) (u : List α) : Edge x y (u++v) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨u++l,r,by simp⟩

theorem Edge.post (h : Edge x y u) (v : List α) : Edge x y (u++v) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l,r++v,by simp⟩

theorem Edge.reverse (h : Edge x y u) : Edge y x u.reverse := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨r.reverse,l.reverse,by simp⟩

theorem Apart.flip (h : Apart u v) : Apart v u := fun _ _ a b => h b a

theorem Apart.reverse (h : Apart u v) : Apart u.reverse v.reverse := by
  intro a b ha hb
  exact (h (x:=b) (y:=a) (by simpa using ha.reverse) (by simpa using hb.reverse)).symm

theorem Apart.suffix {a b : List α} (h : Apart (a++u) (b++v)) :
    Apart u v := fun _ _ ha hb => h (ha.pre a) (hb.pre b)

theorem Apart.initial {a b : List α} (h : Apart (u++a) (v++b)) :
    Apart u v := fun _ _ ha hb => h (ha.post a) (hb.post b)

theorem Apart.tail (h : Apart (x::u) (y::v)) :
    Apart u v := (show Apart ([x]++u) ([y]++v) from h).suffix

theorem Apart.start (h : Apart (x::y::u) (x::y::v)) :
    x = y := h ⟨[],u,rfl⟩ ⟨[],v,rfl⟩

theorem one_common (h : ∀ a ∈ u, a ∈ v → ∀ b ∈ u, b ∈ v → a = b) : Apart u v := by
  intro a b ha hb
  obtain ⟨l,r,rfl⟩ := ha
  obtain ⟨p,q,rfl⟩ := hb
  exact h a (by simp) (by simp) b (by simp) (by simp)

variable {m : Mask α} {b : Bool}

def Early (b : Bool) (x : α) (m : Mask α) :=
  ∃ k r, m = ink (!b) (run x k) ++ (b,x)::r

theorem early_now (b : Bool) (x : α) (m : Mask α) : Early b x ((b,x)::m) :=
  ⟨0,m,rfl⟩

theorem Early.delay (h : Early b x m) : Early b x ((!b,x)::m) := by
  obtain ⟨k,r,rfl⟩ := h
  exact ⟨k+1,r,by rw [run_succ]; rfl⟩

theorem Early.head (h : Early b x m) : (showWord m).head? = some x := by
  obtain ⟨k,r,rfl⟩ := h
  cases k with
  | zero => rfl
  | succ k => rw [run_succ]; rfl

end Hughes.Gap
