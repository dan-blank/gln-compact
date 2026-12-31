/-! What HEADS=1 of the builder rests on. `R` compiled file; `V` what a file above can see of it (well or not, statements, bodies of definitions, tables).
`now`, `fixed`: the text with its faults, and after they are mended; `bad`: the files that failed. -/

/-- One run shows all faults: a file all of whose bad files below keep their statements when mended comes out above heads as it will above the mended files. -/
theorem heads_in_place {R V : Type} (dep : Nat → Nat → Prop) (hdep : ∀ f g, dep f g → g < f) (view : R → V) (bad : Nat → Prop)
    (now fixed : Nat → (Nat → R) → R)
    (reads : ∀ f r s, (∀ g, dep f g → view (r g) = view (s g)) → view (now f r) = view (now f s))
    (kept : ∀ f r, ¬ bad f → fixed f r = now f r)
    (H F : Nat → R) (hG : ∀ f, ¬ bad f → H f = now f H) (hF : ∀ f, F f = fixed f F)
    (ok : Nat → Prop) (down : ∀ f g, ok f → dep f g → ok g)
    (same : ∀ f, ok f → bad f → view (H f) = view (F f)) (f : Nat) (hf : ok f) : view (H f) = view (F f) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    by_cases b : bad f
    · exact same f hf b
    · rw [hG f b, hF f, kept f F b]; exact reads f H F fun g h => ih g (hdep f g h) (down f g hf h)

inductive Below (dep : Nat → Nat → Prop) : Nat → Nat → Prop
  | self f : Below dep f f
  | step {f g h} : dep f g → Below dep g h → Below dep f h

/-- It never looks like a success: if only what stands on `ok` files alone can become `ok`, nothing `ok` has a failed file, heads or `rests` below it. -/
theorem ok_is_real (dep : Nat → Nat → Prop) (ok green : Nat → Prop) (rule : ∀ f, ok f → green f ∧ ∀ g, dep f g → ok g)
    (f g : Nat) (h : Below dep f g) (hf : ok f) : green g := by
  induction h with
  | self f => exact (rule f hf).1
  | step d _ ih => exact ih ((rule _ hf).2 _ d)
#print axioms heads_in_place
#print axioms ok_is_real

/-! What the comparison after a repair may leave out (`inside` in tool/reuse/src/facts.rs). `lib` what a file shows: name -> answer; `names` the names in an answer.
A file above knows the names in its own text and learns others only from answers. -/
inductive Asker (N V R : Type) where
  | done (r : R)
  | ask (n : N) (k : Option V → Asker N V R)
namespace Asker
variable {N V R : Type}
def run (lib : N → Option V) : Asker N V R → R
  | done r => r
  | ask n k => (k (lib n)).run lib
/-- it asks only for names it knows -/
inductive Honest (names : V → N → Prop) : (N → Prop) → Asker N V R → Prop
  | done {K r} : Honest names K (.done r)
  | ask {K n k} : K n → (∀ a, Honest names (fun x => K x ∨ ∃ v, a = some v ∧ names v x) (k a)) → Honest names K (.ask n k)

/-- Constants to which nothing leads cannot matter: `S` holds what the text above can name and all that answers for names in `S` lead to; two files that agree on `S` give the same, whatever else they hold. -/
theorem inside_unseen (names : V → N → Prop) (S : N → Prop) (a b : N → Option V) (agree : ∀ n, S n → a n = b n)
    (closed : ∀ n v, S n → a n = some v → ∀ x, names v x → S x) (K : N → Prop) (r : Asker N V R) (h : Honest names K r) (sub : ∀ n, K n → S n) : r.run a = r.run b := by
  induction h with
  | done => rfl
  | @ask K n k hn _ ih =>
    simp only [run, ← agree n (sub n hn)]
    refine ih (a n) fun x hx => ?_
    rcases hx with hx | ⟨v, hv, hx⟩
    · exact sub x hx
    · exact closed n v (sub n hn) hv x hx
/-- and `agree` cannot be dropped: one name of `S` with another answer is enough for another result -/
theorem inside_needs_agree [DecidableEq V] (a b : N → Option V) (n : N) (h : a n ≠ b n) : ∃ r : Asker N V Bool, r.run a ≠ r.run b :=
  ⟨.ask n fun x => .done (decide (x = a n)), by simp [run, Ne.symm h]⟩
end Asker

/-- Reserved names (`f.eq_1`): who asks for one that is not there makes it (`make`). If each file has either none or that one, both give the same answer. -/
theorem asked_or_not {N V : Type} (make : N → V) (a b : N → Option V) (n : N) (ha : a n = none ∨ a n = some (make n)) (hb : b n = none ∨ b n = some (make n)) :
    (a n).getD (make n) = (b n).getD (make n) := by
  rcases ha with h | h <;> rcases hb with k | k <;> simp [h, k]
#print axioms Asker.inside_unseen
#print axioms Asker.inside_needs_agree
#print axioms asked_or_not
