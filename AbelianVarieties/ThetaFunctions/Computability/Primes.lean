import AbelianVarieties.ThetaFunctions.Computability.PrimitiveRecursive

namespace Five.ComputableFunctions

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem pair {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) := hf.pair hg

@[fun_prop] theorem fst {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem two {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α → γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem succ : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem range : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem factorial : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (two Primrec.nat_mul (succ (fst Computable.snd)) (snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem add : Computable fun a => f a + g a := two Primrec.nat_add hf hg

@[fun_prop] theorem sub : Computable fun a => f a - g a := two Primrec.nat_sub hf hg

@[fun_prop] theorem mul : Computable fun a => f a * g a := two Primrec.nat_mul hf hg

@[fun_prop] theorem div : Computable fun a => f a / g a := two Primrec.nat_div hf hg

@[fun_prop] theorem mod : Computable fun a => f a % g a := two Primrec.nat_mod hf hg

@[fun_prop] theorem max : Computable fun a => max (f a) (g a) := two Primrec.nat_max hf hg

@[fun_prop] theorem min : Computable fun a => min (f a) (g a) := two Primrec.nat_min hf hg

@[fun_prop] theorem pow : Computable fun a => f a ^ g a :=
  two (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

section Int
variable {f g : α → ℤ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem natAbs : Computable fun a => (f a).natAbs :=
  (PrimitiveRecursiveLemmas.natAbs Primrec.id).to_comp.comp hf

@[fun_prop] theorem toNat : Computable fun a => (f a).toNat := PrimitiveRecursiveLemmas.pos.to_comp.comp hf

include hg

end Int

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem cons {x : α → β} (hx : Computable x) : Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem length : Computable fun a => (f a).length := Computable.list_length.comp hf

@[fun_prop] theorem reverse : Computable fun a => (f a).reverse := Computable.list_reverse.comp hf

@[fun_prop] theorem tail : Computable fun a => (f a).tail := Primrec.list_tail.to_comp.comp hf

@[fun_prop] theorem foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (fst Computable.snd))
      (snd Computable.snd)
      (hh.comp ((fst Computable.fst).pair ((snd (snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (foldl (reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((snd Computable.snd).pair (fst Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (cons (snd Computable.snd) (hh.comp (Computable.fst.pair (fst Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

end Five.ComputableFunctions
