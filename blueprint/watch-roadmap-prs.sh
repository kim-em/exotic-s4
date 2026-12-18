#!/usr/bin/env bash
# Exit (printing the PRs) as soon as any batch roadmap PR gets new reviews or comments.
# State file holds the last seen counts; run again after handling to keep watching.
cd "$(dirname "$0")"
STATE=/tmp/roadmap-pr-counts.txt
count() { gh api graphql -f query="{repository(owner:\"TauCetiProject\",name:\"TauCetiRoadmap\"){pullRequest(number:$1){state reviews{totalCount} comments{totalCount} reviewThreads{totalCount}}}}" \
  --jq '.data.repository.pullRequest | "\(.state) \(.reviews.totalCount) \(.comments.totalCount) \(.reviewThreads.totalCount)"'; }
snapshot() { for n in $(cut -f1 roadmap-prs.tsv); do echo "$n $(count $n)"; done; }
[ -f "$STATE" ] || snapshot > "$STATE"
while true; do
  sleep 180
  snapshot > "$STATE.new"
  # A failed API call leaves a PR line with no counts; skip that round.
  grep -qE '^[0-9]+ *$' "$STATE.new" && continue
  if ! diff -q "$STATE" "$STATE.new" >/dev/null; then
    diff "$STATE" "$STATE.new" | grep '^>' ; mv "$STATE.new" "$STATE"; exit 0
  fi
done
