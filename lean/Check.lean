import MeynielLog

-- A separate client checks the type using fully qualified names.
example {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (Pursuit.copNumber G : ℝ) ≤
      Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) +
        99000 * (Real.log (Fintype.card V)) ^ 2 :=
  Pursuit.meyniel_logarithmic G hc hn

#print Pursuit.board
#print Pursuit.CatchesWithin
#print Pursuit.WinsWith
#print Pursuit.copNumber
#check Pursuit.winningTeam
#check Pursuit.meyniel_logarithmic
#print axioms Pursuit.winningTeam
#print axioms Pursuit.meyniel_logarithmic
