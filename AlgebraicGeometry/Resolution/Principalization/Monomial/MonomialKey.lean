import Mathlib
import AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

def sortedPositions {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem sortedPositions_def {n : ℕ} (J : Finset (Fin n)) :
    sortedPositions J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_sortedPositions {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ sortedPositions J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [sortedPositions, List.mem_map, Finset.mem_sort]

structure Key (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def Key.sortedPositions {n : ℕ} (K : Key n) : List ℕ :=
  _root_.Hironaka.MonomialStep.sortedPositions K.positions

def Key.Lt {n n' : ℕ} (K : Key n) (K' : Key n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.sortedPositions K'.sortedPositions)))

def Key.Le {n n' : ℕ} (K : Key n) (K' : Key n') : Prop :=
  K.Lt K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.sortedPositions = K'.sortedPositions)

def key {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Key L.length where
  positions := chosenIndices I m L
  rank := minLevel I m L
  value := maxOrder I m L

@[simp] theorem key_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (key I m L).positions = chosenIndices I m L := rfl

@[simp] theorem key_rank {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (key I m L).rank = minLevel I m L := rfl

@[simp] theorem key_value {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (key I m L).value = maxOrder I m L := rfl

@[simp] theorem key_sortedPositions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (key I m L).sortedPositions = sortedPositions (chosenIndices I m L) := rfl

end MonomialStep

end Hironaka

end
