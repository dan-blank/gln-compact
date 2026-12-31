import Mathlib

namespace Five.PrimitiveRecursiveLemmas

open Encodable
variable {α : Type*} [Primcodable α]

theorem encode_ofNat (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem encode_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem pos : Primrec (fun z : ℤ => z.toNat) := by
  have h : Primrec (fun e : ℕ => if e % 2 = 0 then e / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, encode_ofNat]; split_ifs <;> omega
  | negSucc n => rw [encode_negSucc]; split_ifs <;> omega

theorem neg' : Primrec (fun z : ℤ => (-z).toNat) := by
  have h : Primrec (fun e : ℕ => if e % 2 = 0 then 0 else e / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, encode_ofNat]; split_ifs <;> omega
  | negSucc n => rw [encode_negSucc]; split_ifs <;> omega

theorem natAbs {f : α → ℤ} (hf : Primrec f) : Primrec (fun a => (f a).natAbs) :=
  (Primrec.nat_add.comp (pos.comp hf) (neg'.comp hf)).of_eq fun a => by omega

end Five.PrimitiveRecursiveLemmas
