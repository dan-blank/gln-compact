/-! The order in which Lean loads files, and why `auto` keeps it (lean/src/loadorder.rs). Core Lean only.
`im m`: what file `m` imports. `gone`: the files that go. The words `public`, `meta` and `all` are not in this model. -/
namespace LoadOrder

/-- `importModulesCore`: with `acc` loaded, the imports `l` give `r`. A file that is there is skipped; else its imports come, then it. -/
inductive Loads (im : Nat → List Nat) : List Nat → List Nat → List Nat → Prop
  | nil {acc} : Loads im acc [] acc
  | skip {acc m l r} : m ∈ acc → Loads im acc l r → Loads im acc (m :: l) r
  | file {acc m l a r} : m ∉ acc → Loads im acc (im m) a → Loads im (a ++ [m]) l r → Loads im acc (m :: l) r

/-- What `without_gone` writes: a file that goes is replaced, in its place, by its own imports, again for those that go too. -/
inductive Flat (im : Nat → List Nat) (gone : Nat → Bool) : List Nat → List Nat → Prop
  | nil : Flat im gone [] []
  | stay {m l l'} : gone m = false → Flat im gone l l' → Flat im gone (m :: l) (m :: l')
  | goes {m l a b} : gone m = true → Flat im gone (im m) a → Flat im gone l b → Flat im gone (m :: l) (a ++ b)

/-- What is loaded has its imports loaded. -/
def Closed (im : Nat → List Nat) (acc : List Nat) : Prop := ∀ m ∈ acc, ∀ i ∈ im m, i ∈ acc

def keep (gone : Nat → Bool) (l : List Nat) : List Nat := l.filter fun m => !gone m

variable {im im' : Nat → List Nat} {gone : Nat → Bool}

theorem Loads.append {acc a b r₁ r} (h : Loads im acc a r₁) (k : Loads im r₁ b r) : Loads im acc (a ++ b) r := by
  induction h with
  | nil => exact k
  | skip hm _ ih => exact .skip hm (ih k)
  | file hm h₁ _ _ ih => exact .file hm h₁ (ih k)

theorem Loads.there {acc l} (h : ∀ m ∈ l, m ∈ acc) : Loads im acc l acc := by
  induction l with
  | nil => exact .nil
  | cons m l ih => exact .skip (h m (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem Loads.grows {acc l r} (h : Loads im acc l r) : (∀ x ∈ acc, x ∈ r) ∧ (∀ x ∈ l, x ∈ r) ∧ (Closed im acc → Closed im r) := by
  induction h with
  | nil => simp
  | skip hm _ ih => exact ⟨ih.1, by simpa using ⟨ih.1 _ hm, ih.2.1⟩, ih.2.2⟩
  | @file acc m l a r _ _ _ ih₁ ih₂ =>
    refine ⟨fun x hx => ih₂.1 x (by simp [ih₁.1 x hx]), by simpa using ⟨ih₂.1 m (by simp), ih₂.2.1⟩, fun hc => ih₂.2.2 ?_⟩
    intro x hx i hi
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (ih₁.2.2 hc x hx i hi)
    · obtain rfl := List.mem_singleton.1 hx
      exact List.mem_append_left _ (ih₁.2.1 i hi)

theorem Flat.there {l l' acc} (h : Flat im gone l l') (hc : Closed im acc) (hl : ∀ m ∈ l, m ∈ acc) : ∀ m ∈ l', m ∈ keep gone acc := by
  induction h with
  | nil => simp
  | stay hg _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [keep, hg, hl]
    · exact ih (fun y hy => hl y (by simp [hy])) x hx
  | @goes m l a b _ _ _ ih₁ ih₂ =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih₁ (fun i hi => hc m (hl m (by simp)) i hi) x hx
    · exact ih₂ (fun y hy => hl y (by simp [hy])) x hx

/-- **The rule keeps the order**: when every file that stays has its imports replaced in place, what stays is loaded in the order of before. -/
theorem same_order (new : ∀ m, gone m = false → Flat im gone (im m) (im' m)) {acc l r} (h : Loads im acc l r) :
    ∀ {l'}, Closed im acc → Flat im gone l l' → Loads im' (keep gone acc) l' (keep gone r) := by
  induction h with
  | nil => intro l' _ f; cases f; exact .nil
  | skip hm _ ih =>
    intro l' hc f
    cases f with
    | stay hg f => exact .skip (by simp [keep, hg, hm]) (ih hc f)
    | goes _ f₁ f₂ => exact (Loads.there (f₁.there hc (hc _ hm))).append (ih hc f₂)
  | @file acc m l a r hm h₁ h₂ ih₁ ih₂ =>
    intro l' hc f
    have hc' : Closed im (a ++ [m]) := (Loads.file hm h₁ .nil).grows.2.2 hc
    cases f with
    | stay hg f => exact .file (by simp [keep, hm]) (ih₁ hc (new m hg)) (by simpa [keep, hg] using ih₂ hc' f)
    | goes hg f₁ f₂ => exact (ih₁ hc f₁).append (by simpa [keep, hg] using ih₂ hc' f₂)

/-- `S`, then those of `l` that are not in it. -/
def on (S l : List Nat) : List Nat := S ++ l.filter fun x => !S.contains x

theorem on_there {S acc l r} (h : Loads im acc l r) (hS : Closed im S) (hl : ∀ m ∈ l, m ∈ S) : on S r = on S acc := by
  induction h with
  | nil => rfl
  | skip _ _ ih => exact ih fun x hx => hl x (by simp [hx])
  | @file acc m l a r _ _ _ ih₁ ih₂ =>
    have hm : m ∈ S := hl m (by simp)
    rw [ih₂ fun x hx => hl x (by simp [hx]), ← ih₁ (hS m hm)]
    simp [on, hm]

/-- What a file loads after `S` is what it loads alone, without `S`. So one look at each file is enough, whatever stands above it. -/
theorem Loads.after {S acc l r} (h : Loads im acc l r) (hS : Closed im S) : Loads im (on S acc) l (on S r) := by
  induction h with
  | nil => exact .nil
  | skip hm _ ih => exact .skip (by simp [on, hm, Classical.em]) ih
  | @file acc m l a r hm h₁ _ ih₁ ih₂ =>
    by_cases hs : m ∈ S
    · have e : on S (a ++ [m]) = on S acc := by rw [← on_there h₁ hS (hS m hs)]; simp [on, hs]
      exact .skip (by simp [on, hs]) (e ▸ ih₂)
    · exact .file (by simp [on, hm, hs]) ih₁ (by simpa [on, hs] using ih₂)

theorem Loads.one {acc l r r'} (h : Loads im acc l r) (k : Loads im acc l r') : r = r' := by
  induction h generalizing r' with
  | nil => cases k; rfl
  | skip hm _ ih => cases k with
    | skip _ k => exact ih k
    | file hn _ _ => exact absurd hm hn
  | file hm _ _ ih₁ ih₂ => cases k with
    | skip hn _ => exact absurd hn hm
    | file _ k₁ k₂ => obtain rfl := ih₁ k₁; exact ih₂ k₂

theorem keep_on (S l : List Nat) : keep gone (on S l) = on (keep gone S) (keep gone l) := by
  simp only [keep, on, List.filter_append, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  cases hg : gone x <;> simp [hg]

/-- **The check is enough** (`changed`): a file that stays has the lines of before, none of them to a file that goes, or it was looked at, alone, and
loads the rest in the order of before. Then every list of files that stay is loaded in the order of before, after whatever is there. -/
theorem unchanged (look : ∀ m, gone m = false → (im' m = im m ∧ ∀ i ∈ im m, gone i = false) ∨ ∃ r, Loads im [] (im m) r ∧ Loads im' [] (im' m) (keep gone r))
    {acc l r} (h : Loads im acc l r) (hc : Closed im acc) (hc' : Closed im' (keep gone acc)) (hl : ∀ m ∈ l, gone m = false) :
    Loads im' (keep gone acc) l (keep gone r) := by
  induction h with
  | nil => exact .nil
  | skip hm _ ih => exact .skip (by simp [keep, hm, hl]) (ih hc hc' fun x hx => hl x (by simp [hx]))
  | @file acc m l a r hm h₁ h₂ ih₁ ih₂ =>
    have hg := hl m (by simp)
    have hn : m ∉ keep gone acc := by simp [keep, hm]
    have mine : Loads im' (keep gone acc) (im' m) (keep gone a) := by
      rcases look m hg with ⟨e, he⟩ | ⟨r₀, k, k'⟩
      · rw [e]; exact ih₁ hc hc' he
      · have := k'.after hc'
        rw [show a = on acc r₀ from h₁.one (by simpa [on] using k.after hc), keep_on]
        simpa [on] using this
    have e : keep gone (a ++ [m]) = keep gone a ++ [m] := by simp [keep, hg]
    refine .file hn mine (e ▸ ih₂ ((Loads.file hm h₁ .nil).grows.2.2 hc) ?_ fun x hx => hl x (by simp [hx]))
    rw [e]; exact (Loads.file hn mine .nil).grows.2.2 hc'

/-- A line whose files are there already changes nothing, and neither does one whose files the next line loads first. -/
theorem left_out {acc n m s t} (h : Loads im acc [n] s) (k : Loads im acc [m] (s ++ t)) (hc : Closed im acc)
    (e : on s (s ++ t) = s ++ t) (e' : on s acc = s) : Loads im acc [n, m] (s ++ t) :=
  h.append (b := [m]) (by have := k.after (h.grows.2.2 hc); rwa [e, e'] at this)
/-- What `Loads` says, computed; `n`: at most so many steps deep. -/
def load (im : Nat → List Nat) : Nat → List Nat → List Nat → Option (List Nat)
  | _, acc, [] => some acc
  | 0, _, _ :: _ => none
  | n + 1, acc, m :: l => if m ∈ acc then load im n acc l else (load im n acc (im m)).bind fun a => load im n (a ++ [m]) l

theorem load_sound {n acc l r} (h : load im n acc l = some r) : Loads im acc l r := by
  induction n generalizing acc l r with
  | zero => cases l <;> simp [load] at h; subst h; exact .nil
  | succ n ih =>
    cases l with
    | nil => simp [load] at h; subst h; exact .nil
    | cons m l =>
      simp only [load] at h
      split at h
      · exact .skip ‹_› (ih h)
      · obtain ⟨a, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        exact .file ‹_› (ih h₁) (ih h₂)

/-- **The property**: text `im'` loads what remains of text `im` in its order, for every list of files that stay. -/
def Kept (im im' : Nat → List Nat) (gone : Nat → Bool) : Prop :=
  ∀ l r, (∀ m ∈ l, gone m = false) → Loads im [] l r → Loads im' [] l (keep gone r)

/-- The checker: one look at each file. -/
def check (im im' : Nat → List Nat) (gone : Nat → Bool) (n : Nat) (files : List Nat) : Bool :=
  files.all fun m => gone m || im' m == im m && (im m).all (fun i => !gone i) ||
    match load im n [] (im m), load im' n [] (im' m) with
    | some r, some r' => r' == keep gone r
    | _, _ => false

/-- **What the checker accepts has the property.** `files`: all that import something. -/
theorem check_sound {n files} (all : ∀ m, m ∉ files → im m = [] ∧ im' m = []) (h : check im im' gone n files = true) : Kept im im' gone := by
  intro l r hl k
  refine unchanged (gone := gone) (acc := []) ?_ k (by simp [Closed]) (by simp [Closed, keep]) hl
  intro m hg
  by_cases hm : m ∈ files
  · have := List.all_eq_true.1 h m hm
    simp only [hg, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at this
    rcases this with ⟨e, he⟩ | this
    · exact .inl ⟨e, he⟩
    · split at this
      · rename_i r r' h₁ h₂
        exact .inr ⟨r, load_sound h₁, by rw [← beq_iff_eq.1 this]; exact load_sound h₂⟩
      · simp at this
  · exact .inl (by simp [all m hm])

/-- The rule of replacement in place has the property. -/
theorem rule_kept (new : ∀ m, gone m = false → Flat im gone (im m) (im' m)) : Kept im im' gone := by
  intro l r hl k
  refine same_order new k (by simp [Closed]) ?_
  clear k
  induction l with
  | nil => exact .nil
  | cons m l ih => exact .stay (hl m (by simp)) (ih fun x hx => hl x (by simp [hx]))

/-- `x` stands below `f`: imported, directly or not. -/
inductive Below (im : Nat → List Nat) (f : Nat) : Nat → Prop
  | own {x} : x ∈ im f → Below im f x
  | on {y x} : Below im f y → x ∈ im y → Below im f x

/-- **What no import line can cure**: when `x` stands below `f`, it is loaded before `f`, whatever the lines of all other files. So where a merge puts
`x` below `f` and the old text loaded `f` first, the old order is out of reach. -/
theorem forced {l r a b f x} (h : Loads im [] l r) (e : r = a ++ f :: b) (k : Below im f x) : x ∈ a := by
  have first : ∀ {acc l r}, Loads im acc l r → (∀ a f b, acc = a ++ f :: b → ∀ i ∈ im f, i ∈ a) → ∀ a f b, r = a ++ f :: b → ∀ i ∈ im f, i ∈ a := by
    intro acc l r h
    induction h with
    | nil => exact id
    | skip _ _ ih => exact ih
    | @file acc m l r₁ r _ h₁ _ ih₁ ih₂ =>
      intro ha
      refine ih₂ fun a f b e i hi => ?_
      rcases List.eq_nil_or_concat b with rfl | ⟨b, z, rfl⟩
      · obtain ⟨rfl, e⟩ := List.append_inj' e rfl
        obtain rfl : m = f := by simpa using e
        exact h₁.grows.2.1 i hi
      · have e : r₁ ++ [m] = (a ++ f :: b) ++ [z] := by simpa using e
        exact ih₁ ha a f b (List.append_inj' e rfl).1 i hi
  have first := first h (by simp)
  induction k with
  | own hx => exact first a f b e _ hx
  | @on y x _ hx ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ih
    exact List.mem_append_left _ (first s y (t ++ f :: b) (by simp [e]) x hx)

-- 0 = P, 1 = X, 2 = G (goes, imports P), 3 = Q (X, P), 4 = U (G, Q): in its place accepted, below the others not
private def old : Nat → List Nat | 2 => [0] | 3 => [1, 0] | 4 => [2, 3] | _ => []
example : check old (fun | 3 => [1, 0] | 4 => [0, 3] | _ => []) (· == 2) 20 [2, 3, 4] = true := by decide
example : check old (fun | 3 => [1, 0] | 4 => [3, 0] | _ => []) (· == 2) 20 [2, 3, 4] = false := by decide


#print axioms LoadOrder.check_sound
#print axioms LoadOrder.rule_kept
#print axioms LoadOrder.forced

/-! ## Files that declare nothing (lean/src/hollow.rs)
`says m`: all that file `m` does for those that import it, in order: declarations, attributes, notation, aliases. That it is empty for a hollow file is the one
assumption about Lean; `traps-hollow.sh` asks Lean for every command that `free` lets pass. Names of namespaces are not in it: `opens.rs` looks after these. -/

/-- **Taking hollow files away changes nothing for the others**: a file that stays loads the same others in the same order and sees the same. -/
theorem same_view {D : Type} {says : Nat → List D} (hollow : ∀ m, gone m = true → says m = [])
    (new : ∀ m, gone m = false → Flat im gone (im m) (im' m)) {m r r'} (hm : gone m = false)
    (h : Loads im [] (im m) r) (h' : Loads im' [] (im' m) r') : r' = keep gone r ∧ r'.flatMap says = r.flatMap says := by
  have k := same_order new h (by simp [Closed]) (new m hm)
  have e : r' = keep gone r := h'.one (by simpa [keep] using k)
  refine ⟨e, e ▸ ?_⟩
  clear h h' k e
  induction r with
  | nil => rfl
  | cons a l ih =>
    cases hg : gone a
    · simpa [keep, hg] using ih
    · simpa [keep, hg, hollow a hg] using ih

/-- `u` stays and imports `m` once the files `g` are gone: directly, or through some of these, whose imports came in their place. -/
inductive Above (im : Nat → List Nat) (g : Nat → Prop) : Nat → Nat → Prop
  | one {m u} : m ∈ im u → ¬ g u → Above im g m u
  | through {m v u} : m ∈ im v → g v → Above im g v u → Above im g m u

/-- At most one file imports it. -/
def Few (im : Nat → List Nat) (g : Nat → Prop) (m : Nat) : Prop := ∀ u v, Above im g m u → Above im g m v → u = v

theorem Above.split {g : Nat → Prop} {x m u} (h : Above im (fun y => g y ∨ y = x) m u) :
    Above im g m u ∨ (Above im g m x ∧ Above im g x u) ∨ g x := by
  by_cases gx : g x
  · exact .inr (.inr gx)
  induction h with
  | one hm hu => exact .inl (.one hm fun h => hu (.inl h))
  | through hm hv _ ih =>
    rcases hv with hv | rfl
    · rcases ih with h | ⟨h, k⟩ | h
      · exact .inl (.through hm hv h)
      · exact .inr (.inl ⟨.through hm hv h, k⟩)
      · exact absurd h gx
    · rcases ih with h | ⟨_, k⟩ | h
      · exact .inr (.inl ⟨.one hm gx, h⟩)
      · exact .inr (.inl ⟨.one hm gx, k⟩)
      · exact absurd h gx

theorem Above.stays {g : Nat → Prop} {m u} (h : Above im g m u) : ¬ g u := by
  induction h with
  | one _ h => exact h
  | through _ _ _ ih => exact ih

/-- **The order does not matter**: what is needless stays so when another needless file `x` goes. -/
theorem few_stays {g : Nat → Prop} {x m} (gx : ¬ g x) (hx : Few im g x) (hm : Few im g m) : Few im (fun y => g y ∨ y = x) m := by
  intro u v hu hv
  have nu : u ≠ x := fun e => hu.stays (.inr e)
  have nv : v ≠ x := fun e => hv.stays (.inr e)
  rcases hu.split with a | ⟨a, b⟩ | a <;> rcases hv.split with c | ⟨c, d⟩ | c <;> try exact absurd ‹g x› gx
  · exact hm _ _ a c
  · exact absurd (hm _ _ a c) nu
  · exact absurd (hm _ _ c a) nv
  · exact hx _ _ b d

/-- One round of `needless`: those of `design` that no more file needs. -/
def found (want : List Nat → Nat → Bool) (design g : List Nat) : List Nat := design.filter fun m => !g.contains m && want g m

/-- Its loop, until none is found. -/
def rounds (want : List Nat → Nat → Bool) (design g : List Nat) : List Nat :=
  if found want design g = [] then g else rounds want design (found want design g ++ g)
termination_by (design.filter fun m => !g.contains m).length
decreasing_by
  rename_i h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  have hd := List.mem_filter.1 hx
  have e : (design.filter fun m => !(found want design g ++ g).contains m) =
      (design.filter fun m => !g.contains m).filter fun m => !(found want design g).contains m := by
    rw [List.filter_filter]; apply List.filter_congr; intro y _; simp [Bool.not_or]
  rw [e, List.length_filter_lt_length_iff_exists]
  exact ⟨x, List.mem_filter.2 ⟨hd.1, (Bool.and_eq_true _ _ ▸ hd.2).1⟩, by simpa using hx⟩

/-- **None is left**: it ends (or Lean would not take `rounds`), and then every file of `design` is gone or needed. -/
theorem none_left (want : List Nat → Nat → Bool) (design g : List Nat) :
    ∀ m ∈ design, m ∉ rounds want design g → want (rounds want design g) m = false := by
  fun_induction rounds want design g with
  | case1 g h =>
    intro m hm hn
    have := List.filter_eq_nil_iff.1 h m hm
    simpa [hn] using this
  | case2 g h ih => exact ih

/-- Only files that were to go before, or that declare nothing, go. -/
theorem only_those (want : List Nat → Nat → Bool) (design g : List Nat) : ∀ m ∈ rounds want design g, m ∈ g ∨ m ∈ design := by
  fun_induction rounds want design g with
  | case1 g h => exact fun m hm => .inl hm
  | case2 g h ih =>
    intro m hm
    rcases ih m hm with h | h
    · exact (List.mem_append.1 h).elim (fun h => .inr (List.mem_filter.1 h).1) .inl
    · exact .inr h

end LoadOrder
#print axioms LoadOrder.same_order
#print axioms LoadOrder.unchanged
#print axioms LoadOrder.left_out

#print axioms LoadOrder.same_view
#print axioms LoadOrder.few_stays
#print axioms LoadOrder.none_left
#print axioms LoadOrder.only_those
