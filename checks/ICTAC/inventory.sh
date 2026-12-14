# The pinned sources use one declaration header per line. Match their names to
# compiled comparisons and print the dependency set for every comparison.
awk '
  $1 ~ /^(Theorem|Lemma|Fact|Corollary|Example|Axiom)$/ {
    n=$2; sub(/[:{].*/, "", n)
    if (n=="branch_example" || n=="loop_example") next  # program definitions
    if (n=="big_step_is_partial_function") n="partial"
    if (n ~ /^seq_discriminate/) n="While_" n
    print "checked_" n
  }' upstream/*.v | sort > expected
awk '$1 ~ /^(Theorem|Lemma)$/ && $2 ~ /^checked_/ {print $2}' \
  "$root/checks/ICTAC/"{Compare,Auxiliary}.v | sort > comparisons
diff -u expected comparisons
echo 'Require Import Port Compare Auxiliary.' > Audit.v
awk '{print "Check " $1 "."; print "Print Assumptions " $1 "."}' comparisons >> Audit.v
