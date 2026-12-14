# The pinned sources use one declaration header per line. Match their names to
# compiled comparisons and print the dependency set for every comparison.
awk '
  $1 ~ /^(Theorem|Lemma|Fact|Corollary|Example|Axiom)$/ {
    n=$2; sub(/[:{].*/, "", n)
    if (n=="SE_canonical_step") next  # Abort in Operational.v
    if (n=="encoding_deterministic") n="encoding"
    if (n=="SE_semantic_trans") n="semantic_trans"
    if (n=="traces_of_correspondence") n="traces_of"
    if (n ~ /^box_.*_charact$/) sub(/_charact$/, "", n)
    if (n ~ /^(DLeval_|DLapply_|DLdiamond_|box_weakest_|diamond_weakest_)/) {
      f=FILENAME; sub(/^.*\//, "", f); sub(/\.v$/, "", f); n=f "_" n
    }
    print "checked_" n
  }' upstream/*.v | sort > expected
awk '$1 ~ /^(Theorem|Lemma)$/ && $2 ~ /^checked_/ {print $2}' \
  "$root/checks/TCS/"{Compare,Auxiliary}.v | sort > comparisons
diff -u expected comparisons
echo 'Require Import Port Compare Auxiliary.' > Audit.v
awk '{print "Check " $1 "."; print "Print Assumptions " $1 "."}' comparisons >> Audit.v
