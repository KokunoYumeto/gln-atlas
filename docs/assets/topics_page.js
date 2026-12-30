(function () {
  window.addEventListener('DOMContentLoaded', function () {
    const data = window.GLN_TOPICS_DATA || [];
    const elSearch = document.getElementById('f-search');
    const elPrefix = document.getElementById('f-prefix');
    const elStatus = document.getElementById('f-status');
    const elPrio = document.getElementById('f-prio');
    const elResult = document.getElementById('f-result');
    const elSummary = document.getElementById('dir-summary');
    const elList = document.getElementById('dir-list');

    // Apply URL query parameters
    const params = new URLSearchParams(window.location.search);
    if (params.get('q')) elSearch.value = params.get('q');
    if (params.get('prefix')) elPrefix.value = params.get('prefix');
    if (params.get('status')) elStatus.value = params.get('status');
    if (params.get('prio')) elPrio.value = params.get('prio');
    if (params.get('result')) elResult.value = params.get('result');

    const UPSTREAM_TREE = elList.dataset.upstreamTree;

    function prioBadge(p) {
      if (!p) return '';
      return '<span class="badge badge-p' + p + '">Priority ' + p + '</span>';
    }

    function render() {
      const q = elSearch.value.trim().toLowerCase();
      const pref = elPrefix.value;
      const st = elStatus.value;
      const pr = elPrio.value;
      const res = elResult.value;

      const filtered = data.filter(t => {
        if (pref && t.top !== pref) return false;
        if (st === 'mapped' && !t.mapped) return false;
        if (st === 'wip' && t.mapped) return false;
        if (pr && t.prio !== pr) return false;
        if (res && !t.res_tokens.includes(res)) return false;
        if (q && !t.search_blob.includes(q)) return false;
        return true;
      });

      let sumFiles = 0, sumLines = 0, sumDecls = 0;
      filtered.forEach(t => { sumFiles += t.files; sumLines += t.lines; sumDecls += t.decls; });
      elSummary.textContent =
        'Showing ' + filtered.length.toLocaleString() + ' of ' + data.length.toLocaleString() +
        ' topics (' + sumFiles.toLocaleString() + ' files, ' +
        sumLines.toLocaleString() + ' indexed lines, ' +
        sumDecls.toLocaleString() + ' declarations)';

      const htmlParts = filtered.map(t => {
        const statusBadge = t.mapped
          ? '<span class="badge badge-ok">Mapped</span>'
          : '<span class="badge badge-wip">In progress (MAP_1)</span>';
        const titleLink = t.mapped
          ? '<a href="' + t.map_html + '">' + t.id + ' <code>' + t.prefix + '</code></a>'
          : '<span>' + t.id + ' <code>' + t.prefix + '</code></span>';
        const upstreamPath = t.prefix === 'Challenge' ? (UPSTREAM_TREE.replace('/tree/', '/blob/') + '/Challenge.lean') : (UPSTREAM_TREE + '/' + t.prefix.replace(/\./g, '/'));
        let body = '';
        if (t.mapped) {
          body += '<div class="topic-desc" style="margin-top:0.45rem;">' + t.desc_html + '</div>';
          if (t.decls_html) {
            body += '<div class="card-meta-row"><strong>Main declarations:</strong> <span>' + t.decls_html + '</span></div>';
          }
          if (t.fed_html) {
            body += '<div class="card-meta-row"><strong>Results fed:</strong> <span>' + t.fed_html + '</span></div>';
          }
        } else {
          body += '<div class="card-meta-row"><strong>Top referenced short names in index:</strong> <span><code>' + t.top_refs + '</code></span></div>';
        }
        return (
          '<article class="topic-card" id="' + t.id + '">' +
            '<div class="card-head">' +
              '<div class="card-title">' + titleLink + '</div>' +
              '<div class="card-links">' +
                prioBadge(t.prio) + ' ' + statusBadge +
                ' <span class="mono" style="color:var(--fg-muted);">' +
                  t.files.toLocaleString() + ' files · ' +
                  t.lines.toLocaleString() + ' lines · ' +
                  t.decls.toLocaleString() + ' decls' +
                '</span>' +
                (t.mapped ? ' · <a href="' + t.map_html + '">Read map section →</a>' : '') +
                (t.walk_html ? ' · <a href="' + t.walk_html + '">Walkthrough →</a>' : '') +
                ' · <a href="' + upstreamPath + '" target="_blank" rel="noopener">Lean source ↗</a>' +
              '</div>' +
            '</div>' +
            body +
          '</article>'
        );
      });

      elList.innerHTML = htmlParts.join('\n');
      if (window.renderMathInElement) {
        window.renderMathInElement(elList, {
          delimiters: [
            { left: '$$', right: '$$', display: true },
            { left: '$', right: '$', display: false }
          ],
          ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
          throwOnError: false
        });
      }
    }

    [elSearch, elPrefix, elStatus, elPrio, elResult].forEach(el => {
      el.addEventListener('input', render);
      el.addEventListener('change', render);
    });
    render();
  });
})();
