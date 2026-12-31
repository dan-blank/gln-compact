/- Green under OFFICIAL=1 (build.py: `stamp`, `official`, the last look), whatever happened in the folder and the store before: patched compilers, workers, edits, borrowed files, lost stamps.
A result is modelled as what it was really made of (`Res`); the stamp is what the builder wrote beside it. ASSUMED: sums are the contents they stand for (sha256, size and time of an .olean);
a compile sees only its text with options, the results of its imports, the compiler, the packages and the settings in the stamp; the program does what `write` and `Counts` say (traps-stamp.sh). -/
namespace Official

/-- The texts of a file and of all below it: `okey`. Options are part of the text. -/
inductive Txt where | node (t : Nat) (below : List Txt)
/-- What a result was really made of: who made it, from which text, above which results. -/
inductive Res (M : Type) where | node (m : M) (t : Nat) (below : List (Res M))
variable {M : Type}
def Res.texts : Res M → Txt | .node _ t rs => .node t (rs.map fun r => r.texts)
def Res.makers : Res M → List M | .node m _ rs => m :: rs.flatMap fun r => r.makers

/-- `key`: the texts, `none` if not all below was made from the present texts. `makers`: `none` stands for "unknown". -/
structure Stamp (M : Type) where
  key : Option Txt
  makers : List (Option M)
def lost : Stamp M := ⟨none, [none]⟩
open Classical in
/-- The rule of `stamp` in build.py. `oks`: the present texts of the imports; `below`: their stamps. -/
noncomputable def write (m : M) (t : Nat) (oks : List Txt) (below : List (Stamp M)) : Stamp M :=
  ⟨if below.map (·.key) = oks.map some then some (.node t oks) else none, some m :: below.flatMap (·.makers)⟩

/-- Every way a result with its stamp comes into the folder or the store: a compile by ANY maker, on any results, whatever the present texts are; or the stamp is lost. Keeping, borrowing and linking
move such a pair and make no new one. Heads have no stamp at all. -/
inductive Honest : Res M → Stamp M → Prop
  | made (m t oks) (ps : List (Res M × Stamp M)) : (∀ p ∈ ps, Honest p.1 p.2) → Honest (.node m t (ps.map (·.1))) (write m t oks (ps.map (·.2)))
  | lost {r st} : Honest r st → Honest r lost
/-- What a true stamp says. -/
def Says (st : Stamp M) (r : Res M) : Prop := (∀ k, st.key = some k → r.texts = k) ∧ (none ∉ st.makers → ∀ m ∈ r.makers, some m ∈ st.makers)

theorem keys_eq : ∀ (ps : List (Res M × Stamp M)) (oks : List Txt), (∀ p ∈ ps, Says p.2 p.1) → (ps.map (·.2)).map (·.key) = oks.map some → (ps.map (·.1)).map (fun r => r.texts) = oks
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, k :: oks, s, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨(s p (by simp)).1 k h.1, keys_eq ps oks (fun q m => s q (by simp [m])) h.2⟩
/-- **No stamp lies.** -/
theorem honest_says {r : Res M} {st} (h : Honest r st) : Says st r := by
  induction h with
  | lost _ _ => exact ⟨by simp [Official.lost], by simp [Official.lost]⟩
  | made m t oks ps _ ih =>
    refine ⟨fun k e => ?_, fun n x hx => ?_⟩
    · simp only [write] at e; split at e
      · rename_i c; cases e; rw [Res.texts, keys_eq ps oks ih c]
      · cases e
    · rw [Res.makers] at hx; simp only [write, List.mem_cons, List.mem_flatMap, List.mem_map] at hx n ⊢
      rcases hx with rfl | ⟨r, ⟨p, hp, rfl⟩, hx⟩
      · exact .inl rfl
      · exact .inr ⟨p.2, ⟨p, hp, rfl⟩, (ih p hp).2 (fun c => n (.inr ⟨p.2, ⟨p, hp, rfl⟩, c⟩)) x hx⟩

/-- The text as it is now. `eq` can only hold when no file imports itself round a circle. -/
structure Src where
  text : Nat → Nat
  imp : Nat → List Nat
  okey : Nat → Txt
  eq : ∀ f, okey f = .node (text f) ((imp f).map okey)
/-- `official` in build.py: the stamp has exactly the texts of now, and only good makers. -/
def Counts (good : M → Prop) (s : Src) (f : Nat) (st : Stamp M) : Prop := st.key = some (s.okey f) ∧ ∀ x ∈ st.makers, ∃ m, x = some m ∧ good m

/-- **Green under OFFICIAL: the file was made by a good maker from its text of now, above results of its imports, and the same holds for each of these, down to the last one.** -/
theorem green {good : M → Prop} {s : Src} {f r st} (h : Honest r st) (c : Counts good s f st) :
    r.texts = s.okey f ∧ (∀ m ∈ r.makers, good m) ∧ ∃ m rs, r = .node m (s.text f) rs ∧ good m ∧ rs.map (fun r => r.texts) = (s.imp f).map s.okey ∧ ∀ q ∈ rs, ∀ m ∈ q.makers, good m := by
  have a := honest_says h; have t := a.1 _ c.1
  have g : ∀ m ∈ r.makers, good m := fun m hm => by
    have := a.2 (fun n => by obtain ⟨_, e, _⟩ := c.2 _ n; cases e) m hm
    obtain ⟨_, e, k⟩ := c.2 _ this; cases e; exact k
  refine ⟨t, g, ?_⟩
  cases r with | node m t' rs =>
  rw [Res.texts, s.eq f] at t; injection t with t1 t2; subst t1
  exact ⟨m, rs, rfl, g m (by rw [Res.makers]; simp), t2, fun q hq x hx => g x (by rw [Res.makers]; simp only [List.mem_cons, List.mem_flatMap]; exact .inr ⟨q, hq, hx⟩)⟩

/-! ## The file itself -/
variable {O : Type}
/-- The .olean that came out. -/
def Res.out (run : M → Nat → List O → O) : Res M → O | .node m t rs => run m t (rs.map fun r => r.out run)
/-- The .olean of a build from nothing with the official compiler. -/
def Txt.fresh (lean : Nat → List O → O) : Txt → O | .node t ks => lean t (ks.map fun k => k.fresh lean)
theorem out_fresh {good : M → Prop} {run : M → Nat → List O → O} {lean} (e : ∀ m, good m → run m = lean) : ∀ r : Res M, (∀ m ∈ r.makers, good m) → r.out run = r.texts.fresh lean
  | .node m t rs, g => by
    rw [Res.makers] at g; rw [Res.out, Res.texts, Txt.fresh, e m (g m (by simp)), List.map_map]
    congr 1; apply List.map_congr_left; intro q hq
    exact out_fresh e q fun x hx => g x (by simp only [List.mem_cons, List.mem_flatMap]; exact .inr ⟨q, hq, hx⟩)
/-- **Green under OFFICIAL is the same as a build from nothing with the official compiler**, also if files were kept or borrowed. `e`: all makers that count do what `lean` does; with one compiler, one
Mathlib and `lean` alone there is only one such maker. A line `worker` in official.tsv makes `e` an assumption about our worker. -/
theorem green_fresh {good : M → Prop} {s : Src} {f r st} {run : M → Nat → List O → O} {lean} (e : ∀ m, good m → run m = lean) (h : Honest r st) (c : Counts good s f st) :
    r.out run = (s.okey f).fresh lean := by rw [out_fresh e r (green h c).2.1, (green h c).1]

/-! ## What does not count, and why less is not enough -/
theorem without_stamp (good : M → Prop) (s : Src) (f : Nat) : ¬ Counts good s f lost := fun c => by cases c.1
/-- One wrong maker anywhere below: does not count. -/
theorem one_wrong {good : M → Prop} {s : Src} {f r st m} (h : Honest r st) (hm : m ∈ r.makers) (b : ¬ good m) : ¬ Counts good s f st := fun c => b ((green h c).2.1 m hm)
/-- Text 1 on top of text 0. Maker `true` is official. -/
def two : Src := ⟨fun f => f, fun f => if f = 1 then [0] else [], fun f => if f = 1 then .node 1 [.node 0 []] else .node f [], fun f => by split <;> simp_all⟩
/-- **The old rule (texts only) is not enough**: a true stamp with the right texts, and a wrong maker. -/
theorem texts_not_enough : ∃ (r : Res Bool) (st : Stamp Bool), Honest r st ∧ st.key = some (two.okey 0) ∧ ∃ m ∈ r.makers, m ≠ true :=
  ⟨_, _, .made false 0 [] [] (by simp), by simp [write, two], false, by simp [Res.makers], by simp⟩
/-- **To look at the file's own maker is not enough**: official on top of a patched one. -/
theorem own_not_enough : ∃ (r : Res Bool) (st : Stamp Bool), Honest r st ∧ st.key = some (two.okey 1) ∧ st.makers.head? = some (some true) ∧ ∃ m ∈ r.makers, m ≠ true :=
  ⟨_, _, .made true 1 [.node 0 []] [(_, _)] (by simp only [List.mem_singleton, forall_eq]; exact .made false 0 [] [] (by simp)), by simp [write, two], by simp [write], false, by simp [Res.makers], by simp⟩
end Official
#print axioms Official.green
#print axioms Official.green_fresh
#print axioms Official.texts_not_enough
#print axioms Official.own_not_enough
