#!/usr/bin/env bash
# Exit (printing the PRs) as soon as any batch roadmap PR gets new reviews or comments.
# State file holds the last seen counts; run again after handling to keep watching.
cd "$(dirname "$0")"
STATE=/tmp/roadmap-pr-counts.txt
# One GraphQL query for all PRs (one rate-limit point per round instead of one per PR).
# Any error, or a PR missing from the answer, makes the whole snapshot fail.
snapshot() {
  local q="" n
  for n in $(cut -f1 roadmap-prs.tsv); do
    q="$q p$n: pullRequest(number:$n){number state reviews{totalCount} comments{totalCount} reviewThreads{totalCount}}"
  done
  gh api graphql -f query="{repository(owner:\"TauCetiProject\",name:\"TauCetiRoadmap\"){$q}}" 2>/dev/null \
    | jq -er 'if .errors then error("api") else .data.repository[] | "\(.number) \(.state) \(.reviews.totalCount) \(.comments.totalCount) \(.reviewThreads.totalCount)" end' 2>/dev/null \
    | sort -n
}
good() { [ "$(wc -l < "$1")" -eq "$(cut -f1 roadmap-prs.tsv | wc -l)" ]; }
until [ -f "$STATE" ] && good "$STATE"; do snapshot > "$STATE"; good "$STATE" || sleep 180; done
while true; do
  sleep 180
  snapshot > "$STATE.new"
  # A failed API call gives a short or empty snapshot; skip that round.
  good "$STATE.new" || continue
  if ! diff -q "$STATE" "$STATE.new" >/dev/null; then
    diff "$STATE" "$STATE.new" | grep '^>' ; mv "$STATE.new" "$STATE"; exit 0
  fi
done
