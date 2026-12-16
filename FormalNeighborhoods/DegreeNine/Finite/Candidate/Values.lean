module

public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Basic

/-!
# Leading terms of the candidate wall entries

The independent candidate rows at heights two through five vanish below
their listed leading exponent and have the stated first seven coefficients.
Successive coefficients in the original cusp coordinate are 1080 indices apart.
-/

public section
namespace DegreeNine.Finite

theorem candidateFirstSeven_20 : CandidateFirstSeven 2 0 0
    ![-1/4,3/2,3,4,9/2,6,6] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_21 : CandidateFirstSeven 2 1 810
    ![1,3,3,6,3,9,4] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_30 : CandidateFirstSeven 3 0 0
    ![1/9,-1,3,17,41,78,120] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_31 : CandidateFirstSeven 3 1 1800
    ![3,15,36,69,114,165,246] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_40 : CandidateFirstSeven 4 0 0
    ![-1/16,3/4,-27/8,11/2,183/2,693/2,1829/2] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_41 : CandidateFirstSeven 4 1 2835
    ![13,90,315,806,1716,3195,5502] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_42 : CandidateFirstSeven 4 2 1620
    ![-1/4,9,297/4,275,2901/4,1575,5953/2] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_50 : CandidateFirstSeven 5 0 0
    ![1/25,-3/5,18/5,-49/5,21/5,2547/5,13919/5] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_51 : CandidateFirstSeven 5 1 3888
    ![68,600,2712,8726,22746,51147,103429] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

theorem candidateFirstSeven_52 : CandidateFirstSeven 5 2 2592
    ![1,57,498,2302,7557,20031,45678] := by
  apply candidateFirstSeven_of_check
  · decide +kernel
  · decide +kernel

end DegreeNine.Finite
