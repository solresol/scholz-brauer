"""Reproduce the linear cap forms in Lean from the saved 3,456 graph cases."""
from collections import Counter
import json
from pathlib import Path
import time

from experiment_clift109_box import EDGES, INTER, PAR, min_cost, particular

ROOT = Path(__file__).resolve().parents[1]


def check_flow(coeffs):
    """Endpoint-fixed potentials cancel; each original cap is used at most once."""
    if len(coeffs) != len(EDGES):
        raise ValueError('wrong number of edge coefficients')
    balance = Counter()
    caps = Counter()
    for (head, slot), coeff in zip(EDGES, coeffs):
        tail = PAR[head][slot]
        balance[head] += coeff
        balance[tail] -= coeff
        caps[tail] += max(0, coeff)
    if any(balance[v] for v in INTER) or max(caps.values()) > 1:
        raise ValueError('invalid linear cap bound')


def lean_form(coeffs):
    # Evaluate the edge functional on canonicalA/canonicalB. Both inputs
    # at 8 contain t, and all unlisted canonical edge labels are zero.
    weights = dict(zip(EDGES, coeffs))
    terms = [weights[2, 0], weights[4, 0], weights[8, 0], weights[58, 0],
             weights[28, 0], weights[15, 0], weights[8, 0] + weights[8, 1],
             weights[58, 1], weights[28, 1], weights[5, 0], weights[7, 1], weights[5, 1]]
    expr = ''
    for name, coeff in zip('u v w d1 d2 d3 t p q A1 A2 A3'.split(), terms):
        if coeff:
            mult = f'{abs(coeff)} * ' if abs(coeff) != 1 else ''
            expr += (' - ' if coeff < 0 else ' + ') + mult + 'c.' + name
    return ('-' if expr.startswith(' - ') else '') + expr[3:]


def main():
    started = time.monotonic()
    source = ROOT / 'results/2026-10-18-clift109-box-exclusion.json'
    cases = json.loads(source.read_bytes())['case_records']
    candidates, labels = set(), []
    for row in cases:
        labelling = particular(row['configuration'], row['swap_w_d3'], row['orientation'])
        value, _, coeffs = min_cost(labelling, include_edge_coefficients=True)
        shifts = tuple(labelling[v][k] for v, k in EDGES)
        if value != row['minimum_cost'] or value != sum(a*b for a, b in zip(coeffs, shifts)):
            raise ValueError('edge functional does not attain the saved minimum')
        check_flow(coeffs)
        candidates.add(coeffs)
        labels.append(shifts)

    coverage = {}
    for coeffs in sorted(candidates):
        terms = [(i, k) for i, k in enumerate(coeffs) if k]
        coverage[coeffs] = sum(1 << i for i, labelling in enumerate(labels)
                               if sum(labelling[j]*k for j, k in terms) > 108)
    remaining = (1 << len(cases)) - 1
    forms = []
    while remaining:
        best = max(coverage, key=lambda c: bin(remaining & coverage[c]).count('1'))
        if not remaining & coverage[best]:
            raise ValueError('uncovered cap case')
        remaining &= ~coverage[best]
        forms.append(lean_form(best))

    text = (ROOT / 'lean/ScholzBrauer/Clift109FixtureCaps.lean').read_text()
    table = text.split('private def capLowerBounds', 1)[1].split(':=', 1)[1]
    checked = [term.strip() for term in table.split('[', 1)[1].split(']', 1)[0].split(',')]
    if forms != checked:
        raise ValueError('computed cap forms differ from the Lean table')
    print(f'{len(cases)} cases, {len(candidates)} optimal flows, {len(forms)} Lean forms, '
          f'{time.monotonic()-started:.2f} seconds')


if __name__ == '__main__':
    main()
