(function () {
  const root = document.documentElement;
  let saved;
  try { saved = localStorage.getItem('gln_atlas_theme'); } catch (_) {}
  if (saved === 'dark' || saved === 'light') {
    root.setAttribute('data-theme', saved);
  } else if (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches) {
    root.setAttribute('data-theme', 'dark');
  }

  window.addEventListener('DOMContentLoaded', function () {
    const header = document.querySelector('.site-header');
    function measureHeader() {
      const height = header && getComputedStyle(header).position === 'sticky'
        ? header.getBoundingClientRect().height : 0;
      root.style.setProperty('--reader-offset', Math.ceil(height + 14) + 'px');
    }
    measureHeader();
    if (header && 'ResizeObserver' in window) new ResizeObserver(measureHeader).observe(header);
    const btn = document.getElementById('theme-toggle');
    if (btn) {
      const syncLabel = () => {
        const dark = root.getAttribute('data-theme') === 'dark';
        btn.textContent = dark ? 'Light theme' : 'Dark theme';
      };
      syncLabel();
      btn.addEventListener('click', function () {
        const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
        root.setAttribute('data-theme', next);
        localStorage.setItem('gln_atlas_theme', next);
        syncLabel();
      });
    }

    // Render KaTeX formulas. A long page is typeset block by block as it comes near the screen,
    // so that it answers at once; a short page is typeset whole.
    if (window.renderMathInElement) {
      const KOPT = {
        delimiters: [
          { left: '$$', right: '$$', display: true },
          { left: '$', right: '$', display: false }
        ],
        ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
        throwOnError: false
      };
      const BLOCKS = 'p, li, td, th, h1, h2, h3, h4, h5, h6, dd, dt, blockquote, figcaption, .topic-desc, .card-meta-row';
      const main = document.querySelector('main') || document.body;
      const big = (main.textContent || '').length > 300000;
      if (!big || !('IntersectionObserver' in window)) {
        window.renderMathInElement(document.body, KOPT);
      } else {
        const outside = Array.from(document.body.children).filter(el => el !== main && !el.contains(main));
        outside.forEach(el => window.renderMathInElement(el, KOPT));
        const blocks = Array.from(main.querySelectorAll(BLOCKS)).filter(el => !el.parentElement.closest(BLOCKS));
        const obs = new IntersectionObserver(entries => {
          entries.forEach(en => {
            if (en.isIntersecting) {
              obs.unobserve(en.target);
              window.renderMathInElement(en.target, KOPT);
            }
          });
        }, { rootMargin: '1200px 0px' });
        blocks.forEach(el => obs.observe(el));
      }
    }

    // Re-align a deep link once the initial math layout and fonts have settled.
    const arrival = location.hash;
    let interrupted = false;
    function cancelAlignment() { interrupted = true; }
    for (const event of ['pointerdown', 'keydown', 'wheel', 'touchstart']) {
      window.addEventListener(event, cancelAlignment, {once:true, passive:true});
    }
    if (arrival) {
      const align = () => {
        if (interrupted || location.hash !== arrival) return;
        const target = document.getElementById(arrival.slice(1));
        if (target && target.matches('.topic-heading, .assembly-step')) {
          measureHeader();
          target.scrollIntoView({block:'start', behavior:'instant'});
        }
      };
      window.addEventListener('load', () => {
        align();
        if (document.fonts) document.fonts.ready.then(align);
      }, {once:true});
    }

    // TOC sidebar live filter + scroll spy
    const tocFilter = document.getElementById('toc-filter');
    const tocLinks = Array.from(document.querySelectorAll('.toc-list a'));
    if (tocFilter && tocLinks.length) {
      tocFilter.addEventListener('input', function () {
        const q = tocFilter.value.trim().toLowerCase();
        tocLinks.forEach(a => {
          a.parentElement.style.display = (!q || a.textContent.toLowerCase().includes(q)) ? '' : 'none';
        });
      });
    }
    if (tocLinks.length && 'IntersectionObserver' in window) {
      const byId = new Map();
      tocLinks.forEach(a => {
        const h = a.getAttribute('href');
        if (h && h.startsWith('#')) byId.set(h.slice(1), a);
      });
      const obs = new IntersectionObserver(entries => {
        entries.forEach(en => {
          if (en.isIntersecting) {
            tocLinks.forEach(x => x.classList.remove('active'));
            const hit = byId.get(en.target.id);
            if (hit) hit.classList.add('active');
          }
        });
      }, { rootMargin: '-80px 0px -75% 0px' });
      byId.forEach((_, id) => {
        const el = document.getElementById(id);
        if (el) obs.observe(el);
      });
    }

    // Category filter on index.html 29 Results cards
    const catTabs = Array.from(document.querySelectorAll('.cat-tab'));
    const resCards = Array.from(document.querySelectorAll('.result-card'));
    const resSearch = document.getElementById('results-search');
    let activeCat = 'ALL';
    function filterResults() {
      const q = resSearch ? resSearch.value.trim().toLowerCase() : '';
      resCards.forEach(c => {
        const catOk = activeCat === 'ALL' || c.dataset.cat === activeCat;
        const qOk = !q || c.textContent.toLowerCase().includes(q);
        c.style.display = (catOk && qOk) ? '' : 'none';
      });
    }
    catTabs.forEach(t => {
      t.addEventListener('click', function () {
        catTabs.forEach(x => x.classList.remove('active'));
        t.classList.add('active');
        activeCat = t.dataset.cat;
        filterResults();
      });
    });
    if (resSearch) resSearch.addEventListener('input', filterResults);
  });
})();
